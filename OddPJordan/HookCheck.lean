module

public import OddPJordan.ExtContraction
public import OddPJordan.CommutingCC

set_option linter.style.header false

/-!
# Hook Reduction for `c = 2` (`hook_check_claim1`)

Formalizes `results/half-spin-oddp-hook-check.md` §1 (`84d4eac` / `a392de0`):
* **Claim 1** (`hook_check_claim1`): for every finite-dimensional `A` with unipotent `x` over a
  field `K` of odd prime characteristic `p`, `H = ker μ / im Δ ≃ F_{p-1}(Λ^p(A ⊠ J_2^P))`
  `x`-equivariantly and `e_CC = e_H` in `ZMod p`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section HookCheckClaim1

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Comultiplication `Δ : Λ^p A → Λ^(p - 1) A ⊗ A` (Chevalley `f` on weight `p`). -/
noncomputable def hookComul (p : ℕ) (hp : 1 ≤ p) :
    (⋀[K]^p A) →ₗ[K] ((⋀[K]^(p - 1) A) ⊗[K] A) :=
  (extContractTensor (LinearMap.id : A →ₗ[K] A) (p - 1)).comp
    (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)).toLinearMap

/-- Multiplication `μ : Λ^(p - 1) A ⊗ A → Λ^p A` (Chevalley `e` on weight `p - 2`). -/
noncomputable def hookMul (p : ℕ) (hp : 1 ≤ p) :
    ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p A) :=
  (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))).toLinearMap.comp
    (TensorProduct.lift <|
      LinearMap.mk₂ K
        (fun ω a ↦ exteriorPower.wedge K A (p - 1) 1 ω (exteriorPower.ιMulti K 1 fun _ ↦ a))
        (fun ω₁ ω₂ a ↦ by simp [map_add])
        (fun c ω a ↦ by simp [map_smul])
        (fun ω a₁ a₂ ↦ by
          have h1 : (fun _ : Fin 1 ↦ a₁ + a₂) =
              Function.update (fun _ : Fin 1 ↦ a₁) 0 (a₁ + a₂) := by funext i; fin_cases i; rfl
          have h2 : (fun _ : Fin 1 ↦ a₁) = Function.update (fun _ : Fin 1 ↦ a₁) 0 a₁ := by
            funext i; fin_cases i; rfl
          have h3 : (fun _ : Fin 1 ↦ a₂) = Function.update (fun _ : Fin 1 ↦ a₁) 0 a₂ := by
            funext i; fin_cases i; rfl
          rw [h1, (exteriorPower.ιMulti K 1).map_update_add, ← h2, ← h3, map_add])
        (fun c ω a ↦ by
          have h1 : (fun _ : Fin 1 ↦ c • a) =
              Function.update (fun _ : Fin 1 ↦ a) 0 (c • a) := by funext i; fin_cases i; rfl
          have h2 : (fun _ : Fin 1 ↦ a) = Function.update (fun _ : Fin 1 ↦ a) 0 a := by
            funext i; fin_cases i; rfl
          rw [h1, (exteriorPower.ιMulti K 1).map_update_smul, ← h2, map_smul]))

omit [FiniteDimensional K A] in
/-- Helper: `hookMul` evaluated on a pure tensor `ιMulti (p - 1) u ⊗ₜ a`. -/
private lemma hookMul_tmul_ιMulti (p : ℕ) (hp : 1 ≤ p) (u : Fin (p - 1) → A) (a : A) :
    hookMul (K := K) (A := A) p hp (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a) =
      LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) (Fin.append u (fun _ ↦ a))) := by
  simp only [hookMul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, exteriorPower.wedge_ιMulti]

omit [FiniteDimensional K A] in
/-- Helper: `hookComul` evaluated on `ofEq (ιMulti ((p - 1) + 1) w)`. -/
private lemma hookComul_ofEq_ιMulti (p : ℕ) (hp : 1 ≤ p) (w : Fin ((p - 1) + 1) → A) :
    hookComul (K := K) (A := A) p hp
      (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) w)) =
      ∑ k : Fin ((p - 1) + 1), ((-1 : K) ^ k.1) •
        (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k) := by
  have hinv : LinearEquiv.ofEq (⋀[K]^p A) (⋀[K]^((p - 1) + 1) A)
      (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)
      (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) w)) = exteriorPower.ιMulti K ((p - 1) + 1) w := by
    have h := (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
      (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))).symm_apply_apply
      (exteriorPower.ιMulti K ((p - 1) + 1) w)
    exact h
  simp only [hookComul, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hinv, extContractTensor_ιMulti]
  simp only [LinearMap.id_apply]

omit [FiniteDimensional K A] in
/-- In char `p`, `hookMul ∘ hookComul = 0` on `Λ^p A`. -/
lemma hookMul_comp_hookComul (p : ℕ) [CharP K p] (hp : 1 ≤ p) :
    (hookMul (K := K) (A := A) p hp).comp (hookComul p hp) = 0 := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  have heq : ((hookMul (K := K) (A := A) p hp).comp (hookComul p hp)).comp
      eEq.toLinearMap = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change hookMul p hp (hookComul p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) = 0
    rw [hookComul_ofEq_ιMulti, map_sum]
    have hterm : ∀ k : Fin ((p - 1) + 1),
        hookMul p hp (((-1 : K) ^ k.1) •
          (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k)) =
        ((-1 : K) ^ (p - 1)) • eEq (exteriorPower.ιMulti K ((p - 1) + 1) w) := fun k ↦ by
      rw [map_smul, hookMul_tmul_ιMulti]
      have hkm : k.1 + (p - 1 - k.1) < (p - 1) + 1 := by omega
      let σ : Equiv.Perm (Fin ((p - 1) + 1)) := finShiftCycle k.1 (p - 1 - k.1) hkm
      have hcomp : w ∘ σ = Fin.append (w ∘ k.succAbove) (fun _ ↦ w k) := by
        funext t
        have hkeq : k.1 + (p - 1 - k.1) = p - 1 := by omega
        refine Fin.addCases ?_ ?_ t
        · intro j
          have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.castAdd 1 j)
          rw [hkeq] at hσ
          simp only [Fin.append_left, Function.comp_apply]
          have hj_lt : (Fin.castAdd 1 j).1 < p - 1 := j.2
          by_cases h1 : j.1 < k.1
          · have hst : σ (Fin.castAdd 1 j) = Fin.castAdd 1 j := Fin.ext (by
              change (σ (Fin.castAdd 1 j)).1 = j.1; simpa [h1] using hσ)
            have hjk : j.castSucc < k := h1
            rw [hst, Fin.succAbove_of_castSucc_lt _ _ hjk]; rfl
          · have hst : (σ (Fin.castAdd 1 j)).1 = j.1 + 1 := by
              simpa [h1, hj_lt] using hσ
            have hjk : k ≤ j.castSucc := Nat.le_of_not_lt h1
            rw [Fin.succAbove_of_le_castSucc _ _ hjk]
            exact congrArg w (Fin.ext hst)
        · intro j
          fin_cases j
          have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.natAdd (p - 1) 0)
          rw [hkeq] at hσ
          simp only [Fin.append_right, Function.comp_apply]
          have hnot1 : ¬ p - 1 < k.1 := by omega
          have hst : σ (Fin.natAdd (p - 1) (0 : Fin 1)) = k := Fin.ext (by
            simpa [hnot1] using hσ)
          exact congrArg w hst
      have hperm := (exteriorPower.ιMulti K ((p - 1) + 1)).map_perm w σ
      rw [hcomp] at hperm
      have hι : exteriorPower.ιMulti K ((p - 1) + 1) (Fin.append (w ∘ k.succAbove) (fun _ ↦ w k)) =
          ((-1 : K) ^ (p - 1 - k.1)) • exteriorPower.ιMulti K ((p - 1) + 1) w := by
        rw [hperm, Units.smul_def, finShiftCycle_sign k.1 (p - 1 - k.1) hkm,
          ← Int.cast_smul_eq_zsmul K]
        simp
      rw [hι, map_smul, smul_smul, ← pow_add, Nat.add_sub_of_le (by omega : k.1 ≤ p - 1)]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K (p - 1 + 1)]
    have hpcast : ((p - 1 + 1 : ℕ) : K) = 0 := by
      rw [Nat.sub_add_cancel hp, CharP.cast_eq_zero K p]
    rw [hpcast, zero_smul]
  apply LinearMap.ext; intro z
  have h1 := LinearMap.congr_fun heq (eEq.symm z)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply,
    LinearMap.zero_apply] using h1

omit [FiniteDimensional K A] in
/-- `hookMul` is `x`-equivariant. -/
lemma hookMul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A)
    (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    hookMul p hp (TensorProduct.map (extMap (p - 1) x) x z) = extMap p x (hookMul p hp z) := by
  have heq : (hookMul (K := K) (A := A) p hp).comp (TensorProduct.map (extMap (p - 1) x) x) =
      (extMap p x).comp (hookMul p hp) := by
    apply TensorProduct.ext'
    intro ω a
    let L₁ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p A) :=
      { toFun := fun η ↦ hookMul p hp (extMap (p - 1) x η ⊗ₜ[K] x a)
        map_add' := fun η₁ η₂ ↦ by rw [map_add, TensorProduct.add_tmul, map_add]
        map_smul' := fun c η ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul]; rfl }
    let L₂ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p A) :=
      { toFun := fun η ↦ extMap p x (hookMul p hp (η ⊗ₜ[K] a))
        map_add' := fun η₁ η₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c η ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro u
      change hookMul p hp (extMap (p - 1) x (exteriorPower.ιMulti K (p - 1) u) ⊗ₜ[K] x a) =
        extMap p x (hookMul p hp (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a))
      rw [extMap, exteriorPower.map_apply_ιMulti, hookMul_tmul_ιMulti, hookMul_tmul_ιMulti,
        extMap_ofEq (Nat.sub_add_cancel hp), extMap, exteriorPower.map_apply_ιMulti]
      congr 2
      funext t
      refine Fin.addCases ?_ ?_ t <;> intro j <;> simp
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun heq z

omit [FiniteDimensional K A] in
/-- `hookComul` is `x`-equivariant. -/
lemma hookComul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A) (ω : ⋀[K]^p A) :
    TensorProduct.map (extMap (p - 1) x) x (hookComul p hp ω) = hookComul p hp (extMap p x ω) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  have heq : ((TensorProduct.map (extMap (p - 1) x) x).comp (hookComul p hp)).comp
      eEq.toLinearMap = ((hookComul p hp).comp (extMap p x)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change TensorProduct.map (extMap (p - 1) x) x
        (hookComul p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookComul p hp (extMap p x (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [hookComul_ofEq_ιMulti, extMap_ofEq (Nat.sub_add_cancel hp)]
    change TensorProduct.map (extMap (p - 1) x) x _ =
      hookComul p hp (eEq (exteriorPower.map ((p - 1) + 1) x
        (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [exteriorPower.map_apply_ιMulti, hookComul_ofEq_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti]
    rfl
  have h1 := LinearMap.congr_fun heq (eEq.symm ω)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply] using h1

omit [FiniteDimensional K A] in
/-- `y_T - 1` and `x_T` commute on `Λ^p (A ⊗ K²)`. -/
lemma commute_hook_D_xT (p : ℕ) (x : Module.End K A) :
    Commute (extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)) - 1)
      (extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))) := by
  have h1 : Commute (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
      (TensorProduct.map x (1 : Module.End K (Fin 2 → K))) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a v; simp
  have h2 : Commute (extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)))
      (extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))) := by
    rw [Commute, SemiconjBy, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (exteriorPower.map p) h1.eq
  exact h2.sub_left (Commute.one_left _)

omit [FiniteDimensional K A] in
/-- Helper: `hookMul` is surjective on `Λ^p A`. -/
private lemma hookMul_surjective (p : ℕ) (hp : 1 ≤ p) :
    Function.Surjective (hookMul (K := K) (A := A) p hp) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro y _
  have hmem : eEq.symm y ∈ (⊤ : Submodule K (⋀[K]^((p - 1) + 1) A)) := trivial
  rw [← exteriorPower.ιMulti_span K ((p - 1) + 1) A] at hmem
  have hmap : eEq (eEq.symm y) ∈ LinearMap.range (hookMul (K := K) (A := A) p hp) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨w, rfl⟩
      refine ⟨exteriorPower.ιMulti K (p - 1) (w ∘ Fin.castSucc) ⊗ₜ[K] w (Fin.last (p - 1)), ?_⟩
      rw [hookMul_tmul_ιMulti]
      congr 2
      funext t
      refine Fin.addCases ?_ ?_ t
      · intro j; simp [Fin.castSucc]
      · intro j; fin_cases j
        simp only [Fin.append_right]
        exact congrArg w (Fin.ext (by simp [Fin.last]))
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  simpa using hmap

/-- Helper: `extContractTensor id r : Λ^(r + 1) A → Λ^r A ⊗ A` is injective on every
finite-dimensional vector space `A`. -/
private lemma extContractTensor_id_injective (r : ℕ) :
    Function.Injective (extContractTensor (K := K) (LinearMap.id : A →ₗ[K] A) r) := by
  classical
  let n := finrank K A
  let b : Module.Basis (Fin n) K A := Module.finBasis K A
  let bR := b.exteriorPower r
  let bR1 := b.exteriorPower (r + 1)
  rw [injective_iff_map_eq_zero]
  intro ω hω
  apply bR1.repr.injective
  rw [map_zero]
  ext S
  let eS : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S
  let lastEmb : Fin r ↪o Fin (r + 1) := Fin.succAboveOrderEmb (Fin.last r)
  let eS' : Fin r ↪o Fin n := lastEmb.trans eS
  let S' : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv eS'
  let ψ : ((⋀[K]^r A) ⊗[K] A) →ₗ[K] K :=
    TensorProduct.lift <| LinearMap.mk₂ K
      (fun η a ↦ bR.repr η S' * b.repr a (eS (Fin.last r)))
      (fun η₁ η₂ a ↦ by simp [map_add, add_mul])
      (fun c η a ↦ by simp [map_smul, mul_assoc])
      (fun η a₁ a₂ ↦ by simp [map_add, mul_add])
      (fun c η a ↦ by simp [map_smul]; ring)
  have hbasis : ∀ T : Set.powersetCard (Fin n) (r + 1),
      ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r (bR1 T)) =
        if T = S then (-1 : K) ^ r else 0 := fun T ↦ by
    let eT : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T
    have hbT : bR1 T = exteriorPower.ιMulti K (r + 1) (b ∘ eT) := by
      simp [bR1, exteriorPower.basis_apply, exteriorPower.ιMulti_family, eT]
    rw [hbT, extContractTensor_ιMulti, map_sum]
    have hterm : ∀ k : Fin (r + 1),
        ψ (((-1 : K) ^ k.1) •
            (exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove) ⊗ₜ[K] (b ∘ eT) k)) =
          if T = S ∧ k = Fin.last r then (-1 : K) ^ r else 0 := fun k ↦ by
      rw [map_smul]
      change ((-1 : K) ^ k.1) *
        (bR.repr (exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove)) S' *
          b.repr (b (eT k)) (eS (Fin.last r))) = _
      let eTk : Fin r ↪o Fin n := (Fin.succAboveOrderEmb k).trans eT
      let Tk : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv eTk
      have hιTk : exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove) = bR Tk := by
        simp only [bR, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Tk, eTk,
          Equiv.symm_apply_apply]
        rfl
      rw [hιTk, bR.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hcond : T = S ∧ k = Fin.last r
      · rcases hcond with ⟨rfl, rfl⟩
        have hTk : Tk = S' := rfl
        have heq_e : eT = eS := rfl
        simp [hTk, heq_e, Fin.val_last]
      · simp only [hcond, ↓reduceIte]
        by_cases h1 : Tk = S'
        · by_cases h2 : eT k = eS (Fin.last r)
          · exfalso
            apply hcond
            have heTk : eTk = eS' := Set.powersetCard.ofFinEmbEquiv.injective h1
            have hT_eq_S : T.1 = S.1 := by
              have hmem_emb : ∀ (X : Set.powersetCard (Fin n) (r + 1)) (x : Fin n),
                  x ∈ X.1 ↔ ∃ j : Fin (r + 1), Set.powersetCard.ofFinEmbEquiv.symm X j = x := by
                intro X x
                have hX := Set.powersetCard.ofFinEmbEquiv.apply_symm_apply X
                have hX1 : X.1 = (Set.powersetCard.ofFinEmbEquiv
                    (Set.powersetCard.ofFinEmbEquiv.symm X)).1 := congrArg Subtype.val hX.symm
                rw [hX1]
                simp [Set.powersetCard.ofFinEmbEquiv]
              ext x
              rw [hmem_emb T x, hmem_emb S x]
              change (∃ j, eT j = x) ↔ (∃ j, eS j = x)
              constructor
              · rintro ⟨j, rfl⟩
                by_cases hjk : j = k
                · subst hjk; exact ⟨Fin.last r, h2.symm⟩
                · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
                  have hval : eTk i = eS' i := congrFun (congrArg DFunLike.coe heTk) i
                  refine ⟨lastEmb i, ?_⟩
                  simpa [eTk, eS', hi] using hval.symm
              · rintro ⟨j, rfl⟩
                by_cases hjl : j = Fin.last r
                · subst hjl; exact ⟨k, h2⟩
                · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjl
                  have hval : eTk i = eS' i := congrFun (congrArg DFunLike.coe heTk) i
                  refine ⟨k.succAbove i, ?_⟩
                  rw [← hi]
                  exact hval
            have hTS : T = S := Subtype.ext hT_eq_S
            subst hTS
            have hk : k = Fin.last r := eT.injective h2
            exact ⟨rfl, hk⟩
          · simp [h1, h2]
        · simp [h1]
    simp only [LinearMap.id_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    by_cases hTS : T = S
    · subst hTS
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hTS]
  have h0 : ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r ω) = 0 := by
    rw [hω, map_zero]
  have hexp : ω = ∑ T : Set.powersetCard (Fin n) (r + 1), (bR1.repr ω T) • bR1 T :=
    (bR1.sum_repr ω).symm
  rw [hexp, map_sum, map_sum] at h0
  have hsum : ∑ T : Set.powersetCard (Fin n) (r + 1),
      ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r ((bR1.repr ω T) • bR1 T)) =
      bR1.repr ω S * (-1 : K) ^ r := by
    rw [Finset.sum_eq_single S]
    · rw [map_smul, map_smul, hbasis S]
      simp only [↓reduceIte, smul_eq_mul]
    · intro T _ hTS
      rw [map_smul, map_smul, hbasis T]
      simp only [hTS, ↓reduceIte, smul_zero]
    · intro h; exact (h (Finset.mem_univ S)).elim
  rw [hsum] at h0
  have hne : (-1 : K) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp h0).resolve_right hne

/-- Helper: `hookComul` is injective on `Λ^p A`. -/
private lemma hookComul_injective (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (hookComul (K := K) (A := A) p hp) := by
  have h1 := extContractTensor_id_injective (K := K) (A := A) (p - 1)
  have h2 := (LinearEquiv.ofEq (⋀[K]^p A) (⋀[K]^((p - 1) + 1) A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)).injective
  exact h1.comp h2

/-- Helper: primary decomposition for pairwise coprime polynomials annihilating an endomorphism. -/
private lemma primary_decomp_of_pairwise_coprime {V ι : Type*} [AddCommGroup V] [Module K V]
    [Fintype ι] (C : Module.End K V) (P : ι → Polynomial K)
    (hcop : Pairwise fun i j ↦ IsCoprime (P i) (P j))
    (hann : Polynomial.aeval C (∏ i : ι, P i) = 0) :
    ∃ e : (∀ i : ι, LinearMap.ker (Polynomial.aeval C (P i))) ≃ₗ[K] V,
      (∀ v, e v = ∑ i : ι, (v i).1) ∧
      ∀ (T : Module.End K V), Commute T C →
        ∃ (hinv : ∀ i : ι, ∀ x ∈ LinearMap.ker (Polynomial.aeval C (P i)),
            T x ∈ LinearMap.ker (Polynomial.aeval C (P i))),
          ∀ v, e (LinearMap.piMap (fun i ↦ T.restrict (hinv i)) v) = T (e v) := by
  classical
  let Vsub (i : ι) : Submodule K V := LinearMap.ker (Polynomial.aeval C (P i))
  have hspan : ∀ S : Finset ι,
      LinearMap.ker (Polynomial.aeval C (∏ i ∈ S, P i)) ≤ ⨆ i ∈ S, Vsub i := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro v hv
      simp only [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hv
      subst hv; exact zero_mem _
    | insert a S ha ih =>
      have hcopS : IsCoprime (P a) (∏ i ∈ S, P i) :=
        IsCoprime.prod_right fun i hi ↦ hcop (fun heq ↦ ha (heq ▸ hi))
      obtain ⟨u, w, huw⟩ := hcopS
      intro v hv
      rw [Finset.prod_insert ha, map_mul] at hv
      have hv_split : v = Polynomial.aeval C (w * ∏ i ∈ S, P i) v +
          Polynomial.aeval C (u * P a) v := by
        have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval C) huw) v
        simp only [map_add, map_one, LinearMap.add_apply, Module.End.one_apply] at h1
        calc v = Polynomial.aeval C (u * P a) v + Polynomial.aeval C (w * ∏ i ∈ S, P i) v :=
              h1.symm
          _ = Polynomial.aeval C (w * ∏ i ∈ S, P i) v + Polynomial.aeval C (u * P a) v :=
              add_comm _ _
      have h1 : Polynomial.aeval C (w * ∏ i ∈ S, P i) v ∈ Vsub a := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hmul : P a * (w * ∏ i ∈ S, P i) = w * (P a * ∏ i ∈ S, P i) := by ring
        rw [hmul, map_mul, map_mul, Module.End.mul_apply]
        have hv' : (Polynomial.aeval C (P a) * Polynomial.aeval C (∏ i ∈ S, P i)) v = 0 := hv
        rw [hv', map_zero]
      have h2 : Polynomial.aeval C (u * P a) v ∈ ⨆ i ∈ S, Vsub i := by
        apply ih
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hmul : (∏ i ∈ S, P i) * (u * P a) = u * (P a * ∏ i ∈ S, P i) := by ring
        rw [hmul, map_mul, map_mul, Module.End.mul_apply]
        have hv' : (Polynomial.aeval C (P a) * Polynomial.aeval C (∏ i ∈ S, P i)) v = 0 := hv
        rw [hv', map_zero]
      rw [hv_split]
      refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem a
        (Submodule.mem_iSup_of_mem (Finset.mem_insert_self a S) h1)) ?_
      have hle : (⨆ i ∈ S, Vsub i) ≤ ⨆ i ∈ insert a S, Vsub i :=
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl
      exact hle h2
  have htop : ⨆ i : ι, Vsub i = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : v ∈ LinearMap.ker (Polynomial.aeval C (∏ i : ι, P i)) := by
      rw [LinearMap.mem_ker, hann, LinearMap.zero_apply]
    have h := hspan Finset.univ hmem
    simpa using h
  have hproj : ∀ i : ι, ∃ π : Module.End K V,
      (∀ v, π v ∈ Vsub i) ∧ (∀ x ∈ Vsub i, π x = x) ∧ (∀ j, j ≠ i → ∀ x ∈ Vsub j, π x = 0) := by
    intro i
    have hcop_i : IsCoprime (P i) (∏ j ∈ Finset.univ.erase i, P j) :=
      IsCoprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
    obtain ⟨u, w, huw⟩ := hcop_i
    refine ⟨Polynomial.aeval C (w * ∏ j ∈ Finset.univ.erase i, P j), ?_, ?_, ?_⟩
    · intro v
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
      have hmul : P i * (w * ∏ j ∈ Finset.univ.erase i, P j) = w * ∏ j : ι, P j := by
        rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i)]; ring
      rw [hmul, map_mul, hann, mul_zero, LinearMap.zero_apply]
    · intro x hx
      have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval C) huw) x
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply] at h1
      rw [LinearMap.mem_ker.mp hx, map_zero, zero_add] at h1
      simpa [map_mul] using h1
    · intro j hji x hx
      have hprod : ∏ k ∈ Finset.univ.erase i, P k =
          P j * ∏ k ∈ (Finset.univ.erase i).erase j, P k :=
        (Finset.mul_prod_erase _ P (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).symm
      rw [hprod]
      have hmul : w * (P j * ∏ k ∈ (Finset.univ.erase i).erase j, P k) =
          (w * ∏ k ∈ (Finset.univ.erase i).erase j, P k) * P j := by ring
      rw [hmul, map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
  let toF : (∀ i : ι, Vsub i) →ₗ[K] V :=
    { toFun := fun v ↦ ∑ i : ι, (v i).1
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum] }
  have hbij : Function.Bijective toF := by
    constructor
    · intro u v huv
      funext i
      obtain ⟨π, _, hπ_i, hπ_ne⟩ := hproj i
      have h1 : π (toF u) = (u i).1 := by
        change π (∑ j : ι, (u j).1) = (u i).1
        rw [map_sum, Finset.sum_eq_single i]
        · exact hπ_i _ (u i).2
        · intro j _ hji; exact hπ_ne j hji _ (u j).2
        · intro h; exact (h (Finset.mem_univ i)).elim
      have h2 : π (toF v) = (v i).1 := by
        change π (∑ j : ι, (v j).1) = (v i).1
        rw [map_sum, Finset.sum_eq_single i]
        · exact hπ_i _ (v i).2
        · intro j _ hji; exact hπ_ne j hji _ (v j).2
        · intro h; exact (h (Finset.mem_univ i)).elim
      exact Subtype.ext (by rw [← h1, huv, h2])
    · intro x
      have hrng : LinearMap.range toF = ⊤ := by
        rw [eq_top_iff, ← htop]
        refine iSup_le fun i z hz ↦ ⟨Pi.single (M := fun j ↦ Vsub j) i ⟨z, hz⟩, ?_⟩
        change ∑ j : ι, (Pi.single (M := fun j ↦ Vsub j) i (⟨z, hz⟩ : Vsub i) j).1 = z
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hx : x ∈ LinearMap.range toF := by rw [hrng]; trivial
      exact hx
  let e := LinearEquiv.ofBijective toF hbij
  refine ⟨e, fun _ ↦ rfl, fun T hTC ↦ ?_⟩
  have hcomm_p : ∀ q : Polynomial K, Commute T (Polynomial.aeval C q) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_right ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute T (C ^ n) := hTC.pow_right n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  have hinv : ∀ i : ι, ∀ x ∈ Vsub i, T x ∈ Vsub i := fun i x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have hc := LinearMap.congr_fun (hcomm_p (P i)).eq.symm x
    change Polynomial.aeval C (P i) (T x) = T (Polynomial.aeval C (P i) x) at hc
    rw [hc, hx, map_zero]
  refine ⟨hinv, fun v ↦ ?_⟩
  change ∑ i : ι, T (v i).1 = T (∑ i : ι, (v i).1)
  rw [map_sum]

/-- Helper: `(A ⊗ (Fin 2 → K)) ≃ₗ[K] (A × A)` sending `a ⊗ v ↦ (v 0 • a, v 1 • a)`. -/
private noncomputable def tensorFinTwoEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    (A ⊗[K] (Fin 2 → K)) ≃ₗ[K] (A × A) :=
  let toF : (A ⊗[K] (Fin 2 → K)) →ₗ[K] (A × A) :=
    TensorProduct.lift
      (LinearMap.mk₂ K (fun a (v : Fin 2 → K) ↦ (v 0 • a, v 1 • a))
        (fun a₁ a₂ v ↦ Prod.ext (smul_add _ _ _) (smul_add _ _ _))
        (fun c a v ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _))
        (fun a v₁ v₂ ↦ Prod.ext (add_smul _ _ _) (add_smul _ _ _))
        (fun c a v ↦ Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))
  let invF : (A × A) →ₗ[K] (A ⊗[K] (Fin 2 → K)) :=
    LinearMap.coprod
      (TensorProduct.mk K A (Fin 2 → K) |>.flip (Pi.single 0 1))
      (TensorProduct.mk K A (Fin 2 → K) |>.flip (Pi.single 1 1))
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun ⟨a, b⟩ ↦ by
      simp [toF, invF])
    (TensorProduct.ext' fun a v ↦ by
      have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : K) + v 1 • Pi.single (1 : Fin 2) (1 : K) := by
        funext i; fin_cases i <;> simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.coprod_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul'])

/-- Raising `sl₂` operator on `A × A`: `(a, b) ↦ (b, 0)`. -/
private noncomputable def hookE (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  (LinearMap.inl K A A).comp (LinearMap.snd K A A)

/-- Lowering `sl₂` operator on `A × A`: `(a, b) ↦ (0, a)`. -/
private noncomputable def hookF (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  (LinearMap.inr K A A).comp (LinearMap.fst K A A)

/-- Cartan `sl₂` operator on `A × A`: `(a, b) ↦ (a, -b)`. -/
private noncomputable def hookH (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  LinearMap.prodMap 1 (-1)

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_tmul (a : A) (v : Fin 2 → K) :
    tensorFinTwoEquiv K A (a ⊗ₜ[K] v) = (v 0 • a, v 1 • a) := rfl

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_intertwine_x (x : Module.End K A) :
    (tensorFinTwoEquiv K A).toLinearMap.comp
        (TensorProduct.map x (1 : Module.End K (Fin 2 → K))) =
      (LinearMap.prodMap x x).comp (tensorFinTwoEquiv K A).toLinearMap := by
  apply TensorProduct.ext'; intro a v
  simp [tensorFinTwoEquiv_tmul]

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_intertwine_y :
    (tensorFinTwoEquiv K A).toLinearMap.comp
        (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)) =
      (1 + hookE K A).comp (tensorFinTwoEquiv K A).toLinearMap := by
  apply TensorProduct.ext'; intro a v
  change (jordanBlock K 2 v 0 • a, jordanBlock K 2 v 1 • a) =
    (v 0 • a, v 1 • a) + (v 1 • a, 0)
  have h0 : jordanBlock K 2 v 0 = v 0 + v 1 := by
    simp [jordanBlock, shift]
  have h1 : jordanBlock K 2 v 1 = v 1 := by
    simp [jordanBlock, shift]
  rw [h0, h1, add_smul]
  exact Prod.ext rfl (add_zero _).symm


/-- Casimir operator `4 f e + h(h + 2)` on `Λ^p (A × A)`. -/
private noncomputable def hookCasimir (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  (4 : K) • (derivationExt p (hookF K A) * derivationExt p (hookE K A)) +
    derivationExt p (hookH K A) * (derivationExt p (hookH K A) + (2 : K) • 1)

/-- Nonzero Casimir eigenvalues `4 k (k - 1)` for `2 ≤ k ≤ (p - 1) / 2`. -/
private def hookCasEig (K : Type*) [Field K] (k : ℕ) : K :=
  (4 * k * (k - 1) : ℕ)

/-- Index type for the Casimir primary decomposition of `Λ^p (A × A)`: `none` is the top block
`ker(C^2)` and `some k` is the eigenspace `ker(C - c(k))`. -/
private abbrev HookIdx (p : ℕ) := Option {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}

/-- Primary-decomposition polynomials `X^2` (for `none`) and `X - c(k)` (for `some k`). -/
private noncomputable def hookCasPoly (K : Type*) [Field K] (p : ℕ) : HookIdx p → Polynomial K
  | none => Polynomial.X ^ 2
  | some k => Polynomial.X - Polynomial.C (hookCasEig K k.1)

/-- Helper: `(ccExpectedPoly p x 2).coeff p = -sdim p (extMap p (prodMap x x))`. -/
private lemma ccExpectedPoly_two_coeff_eq_neg_sdim (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K A} (hx : IsUnipotent x) :
    (ccExpectedPoly p x 2).coeff p = -sdim p (extMap p (LinearMap.prodMap x x)) := by
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  rw [coeff_ccExpectedPoly]
  have hpow : (-1 : ZMod p) ^ ((2 - 1) * p) = -1 := by
    simp only [Nat.reduceSub, one_mul]
    exact hp_odd.neg_one_pow
  rw [hpow, neg_one_mul]
  congr 1
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin (p + 1),
      (sdimLambdaPoly p x).coeff i.1 * (sdimLambdaPoly p x).coeff (p - i.1) =
        sdim p (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x)) := fun i ↦ by
    rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly,
      sdim_tensorMap p hp_ne2 (isUnipotent_extMap p hx i.1) (isUnipotent_extMap p hx (p - i.1))]
  have hunip : ∀ i : Fin (p + 1),
      IsUnipotent (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x)) := fun i ↦
    IsUnipotent.tensorMap (isUnipotent_extMap p hx i.1) (isUnipotent_extMap p hx (p - i.1))
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sdim_piMap p _ hunip]
  exact OddPBarrier.sdim_conj p _ _ (extProdEquiv K A A p) (fun v ↦ extProdEquiv_naturality x x p v)

/-- Weight subspace `W_i = im(extProdSummand K A A p i)` of `Λ^p (A × A)`. -/
private noncomputable def hookW (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (i : Fin (p + 1)) : Submodule K (⋀[K]^p (A × A)) :=
  LinearMap.range (extProdSummand K A A p i)

/-- Weight projection onto `W_i` inside `Λ^p (A × A)`. -/
private noncomputable def hookProj (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1)) : Module.End K (⋀[K]^p (A × A)) :=
  (extProdSummand K A A p i).comp ((LinearMap.proj i).comp (extProdEquiv K A A p).symm.toLinearMap)

private lemma hookProj_summand (p : ℕ) (i j : Fin (p + 1))
    (z : (⋀[K]^j.1 A) ⊗[K] (⋀[K]^(p - j.1) A)) :
    hookProj K A p i (extProdSummand K A A p j z) =
      if i = j then extProdSummand K A A p j z else 0 := by
  classical
  let s : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) j z
  have hsingle : extProdEquiv K A A p s = extProdSummand K A A p j z := by
    simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · simp [s]
    · intro k _ hkj; simp [s, Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hsymm : (extProdEquiv K A A p).symm (extProdSummand K A A p j z) = s := by
    rw [← hsingle, LinearEquiv.symm_apply_apply]
  change extProdSummand K A A p i ((extProdEquiv K A A p).symm (extProdSummand K A A p j z) i) = _
  rw [hsymm]
  by_cases hij : i = j
  · subst hij; simp [s]
  · simp [s, hij]

private lemma hookProj_sum_eq_one (p : ℕ) :
    ∑ i : Fin (p + 1), hookProj K A p i = 1 := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.coe_sum, Finset.sum_apply, Module.End.one_apply, hookProj,
    LinearMap.comp_apply, LinearMap.proj_apply]
  have h := (extProdEquiv K A A p).apply_symm_apply v
  simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] at h
  exact h

private lemma hookProj_mem_W (p : ℕ) (i : Fin (p + 1)) (v : ⋀[K]^p (A × A)) :
    hookProj K A p i v ∈ hookW K A p i :=
  ⟨(extProdEquiv K A A p).symm v i, rfl⟩

private lemma hookProj_eq_self_of_mem_W (p : ℕ) (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : hookProj K A p i v = v := by
  rcases hv with ⟨z, rfl⟩
  rw [hookProj_summand]; simp

private lemma hookProj_eq_zero_of_mem_W_ne (p : ℕ) {i j : Fin (p + 1)} (hij : i ≠ j)
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p j) : hookProj K A p i v = 0 := by
  rcases hv with ⟨z, rfl⟩
  rw [hookProj_summand]; simp [hij]

private lemma hookProj_commute_of_preserves_W (p : ℕ) {T : Module.End K (⋀[K]^p (A × A))}
    (hT : ∀ i : Fin (p + 1), ∀ v ∈ hookW K A p i, T v ∈ hookW K A p i) (i : Fin (p + 1)) :
    Commute T (hookProj K A p i) := by
  rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
  have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
    simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
  change T (hookProj K A p i v) = hookProj K A p i (T v)
  conv_rhs => rw [hv, map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · exact (hookProj_eq_self_of_mem_W p i (hT i _ (hookProj_mem_W p i v))).symm
  · intro j _ hji
    exact hookProj_eq_zero_of_mem_W_ne p (Ne.symm hji) (hT j _ (hookProj_mem_W p j v))
  · intro h; exact (h (Finset.mem_univ i)).elim

omit [FiniteDimensional K A] in
private lemma hook_sl2_base :
    hookE K A * hookF K A - hookF K A * hookE K A = hookH K A ∧
    hookH K A * hookE K A - hookE K A * hookH K A = (2 : K) • hookE K A ∧
    hookH K A * hookF K A - hookF K A * hookH K A = (-2 : K) • hookF K A ∧
    hookE K A ^ 2 = 0 ∧
    hookF K A ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookE, hookF, hookH]) (by simp [hookE, hookF, hookH])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookE, hookH, two_smul]) (by simp [hookE, hookH])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookF, hookH])
      (by simp [hookF, hookH, neg_smul, two_smul, sub_eq_add_neg])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    simp [sq, hookE]
  · apply LinearMap.ext; rintro ⟨a, b⟩
    simp [sq, hookF]

omit [FiniteDimensional K A] in
private lemma hook_sl2_ext (p : ℕ) :
    let e := derivationExt p (hookE K A)
    let f := derivationExt p (hookF K A)
    let h := derivationExt p (hookH K A)
    let C := hookCasimir K A p
    e * f - f * e = h ∧
    h * e - e * h = (2 : K) • e ∧
    h * f - f * h = (-2 : K) • f ∧
    C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) ∧
    Commute C e ∧ Commute C f ∧ Commute C h := by
  obtain ⟨hEF, hHE, hHF, _, _⟩ := hook_sl2_base (K := K) (A := A)
  let e := derivationExt p (hookE K A)
  let f := derivationExt p (hookF K A)
  let h := derivationExt p (hookH K A)
  let C := hookCasimir K A p
  have hef : e * f - f * e = h := by rw [derivationExt_bracket, hEF]
  have hhe : h * e - e * h = (2 : K) • e := by rw [derivationExt_bracket, hHE, derivationExt_smul]
  have hhf : h * f - f * h = (-2 : K) • f := by rw [derivationExt_bracket, hHF, derivationExt_smul]
  have hef_eq : e * f = f * e + h := eq_add_of_sub_eq' hef
  have hhe_eq : h * e = e * h + (2 : K) • e := eq_add_of_sub_eq' hhe
  have hhf_eq : h * f = f * h + (-2 : K) • f := eq_add_of_sub_eq' hhf
  have hC_alt : C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) := by
    change (4 : K) • (f * e) + h * (h + (2 : K) • 1) = (4 : K) • (e * f) + h * (h - (2 : K) • 1)
    rw [hef_eq, smul_add, mul_add, mul_sub, mul_smul_comm, mul_one]
    have h4 : (4 : K) • h = (2 : K) • h + (2 : K) • h := by
      rw [← add_smul]; norm_num
    rw [h4]; abel
  have hCe : Commute C e := by
    rw [Commute, SemiconjBy]
    have h1 : C * e = (4 : K) • (e * f * e) + h * (h - (2 : K) • 1) * e := by
      rw [hC_alt, add_mul, smul_mul_assoc]
    have h2 : e * C = (4 : K) • (e * f * e) + e * (h * (h + (2 : K) • 1)) := by
      change e * ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) = _
      rw [mul_add, mul_smul_comm, mul_assoc]
    rw [h1, h2]
    congr 1
    calc h * (h - (2 : K) • 1) * e = h * (h * e - (2 : K) • e) := by
            rw [mul_assoc, sub_mul, smul_mul_assoc, one_mul]
      _ = h * (e * h) := by rw [hhe_eq, add_sub_cancel_right]
      _ = (h * e) * h := (mul_assoc _ _ _).symm
      _ = (e * h + (2 : K) • e) * h := by rw [hhe_eq]
      _ = e * (h * (h + (2 : K) • 1)) := by
            rw [add_mul, smul_mul_assoc, mul_add, mul_add, mul_smul_comm, mul_one, mul_assoc,
              mul_smul_comm]
  have hCf : Commute C f := by
    rw [Commute, SemiconjBy]
    have h1 : C * f = (4 : K) • (f * e * f) + h * (h + (2 : K) • 1) * f := by
      change ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) * f = _
      rw [add_mul, smul_mul_assoc]
    have h2 : f * C = (4 : K) • (f * e * f) + f * (h * (h - (2 : K) • 1)) := by
      rw [hC_alt, mul_add, mul_smul_comm, mul_assoc]
    rw [h1, h2]
    congr 1
    calc h * (h + (2 : K) • 1) * f = h * (h * f + (2 : K) • f) := by
            rw [mul_assoc, add_mul, smul_mul_assoc, one_mul]
      _ = h * (f * h) := by rw [hhf_eq, add_assoc, neg_smul, neg_add_cancel, add_zero]
      _ = (h * f) * h := (mul_assoc _ _ _).symm
      _ = (f * h + (-2 : K) • f) * h := by rw [hhf_eq]
      _ = f * (h * (h - (2 : K) • 1)) := by
            rw [add_mul, neg_smul, neg_mul, smul_mul_assoc, mul_sub, mul_sub, mul_smul_comm,
              mul_one, mul_assoc, mul_smul_comm, sub_eq_add_neg]
  have hCh : Commute C h := by
    rw [Commute, SemiconjBy]
    have h1 : h * (f * e) = (f * e) * h := by
      calc h * (f * e) = (h * f) * e := (mul_assoc _ _ _).symm
        _ = (f * h + (-2 : K) • f) * e := by rw [hhf_eq]
        _ = f * (h * e) + (-2 : K) • (f * e) := by rw [add_mul, mul_assoc, smul_mul_assoc]
        _ = f * (e * h + (2 : K) • e) + (-2 : K) • (f * e) := by rw [hhe_eq]
        _ = (f * e) * h + (2 : K) • (f * e) + (-2 : K) • (f * e) := by
              rw [mul_add, mul_assoc, mul_smul_comm]
        _ = (f * e) * h := by rw [add_assoc, neg_smul, add_neg_cancel, add_zero]
    have h2 : (h * h + (2 : K) • (h * 1)) * h = h * (h * h + (2 : K) • (h * 1)) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    change ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) * h =
      h * ((4 : K) • (f * e) + h * (h + (2 : K) • 1))
    rw [mul_add h h, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← h1, h2]
  exact ⟨hef, hhe, hhf, hC_alt, hCe, hCf, hCh⟩

/-- Helper: cardinality of `{t : Fin p | t.1 < k}` is `k` when `k ≤ p`. -/
private lemma card_filter_fin_lt (p k : ℕ) (hk : k ≤ p) :
    (Finset.univ.filter (fun t : Fin p ↦ t.1 < k)).card = k := by
  let emb : Fin k ↪ Fin p :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩,
      fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)⟩
  have hbij : Finset.univ.filter (fun t : Fin p ↦ t.1 < k) = Finset.univ.map emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

omit [FiniteDimensional K A] in
private lemma hookH_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookH K A) v = ((2 * i.1 : ℕ) : K) • v := by
  rcases hv with ⟨z, rfl⟩
  have hL : (derivationExt p (hookH K A)).comp (extProdSummand K A A p i) =
      ((2 * i.1 : ℕ) : K) • extProdSummand K A A p i := by
    apply TensorProduct.ext'; intro a b
    let M₁ : (⋀[K]^i.1 A) →ₗ[K] (⋀[K]^(p - i.1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ derivationExt p (hookH K A) (extProdSummand K A A p i (x ⊗ₜ y)))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    let M₂ : (⋀[K]^i.1 A) →ₗ[K] (⋀[K]^(p - i.1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ ((2 * i.1 : ℕ) : K) • extProdSummand K A A p i (x ⊗ₜ y))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, smul_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, smul_comm])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, smul_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, smul_comm])
    have hM : M₁ = M₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
      change derivationExt p (hookH K A)
          (extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ
            exteriorPower.ιMulti K (p - i.1) w)) =
        ((2 * i.1 : ℕ) : K) •
          extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ
            exteriorPower.ιMulti K (p - i.1) w)
      have hi : i.1 + (p - i.1) = p := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hi, derivationExt_ιMulti]
      let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hi.symm
      have hterm : ∀ t : Fin p,
          exteriorPower.ιMulti K p (Function.update f t (hookH K A (f t))) =
            (if t.1 < i.1 then (1 : K) else -1) • exteriorPower.ιMulti K p f := fun t ↦ by
        have hft : hookH K A (f t) = (if t.1 < i.1 then (1 : K) else -1) • f t := by
          by_cases ht : t.1 < i.1
          · simp only [ht, ↓reduceIte, one_smul]
            have hcast : Fin.cast hi.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ := Fin.ext rfl
            simp only [f, Function.comp_apply, hcast, Fin.append_left]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
          · simp only [ht, ↓reduceIte, neg_smul, one_smul]
            have hcast : Fin.cast hi.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ :=
              Fin.ext (by simp; omega)
            simp only [f, Function.comp_apply, hcast, Fin.append_right]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
        rw [hft, (exteriorPower.ιMulti K p).map_update_smul]
        have hupd : Function.update f t (f t) = f := by
          funext s; by_cases hs : s = t <;> simp [hs]
        rw [hupd]
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin p ↦ t.1 < i.1)]
      have hcard1 : (Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1)).card = i.1 :=
        card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)
      have hcard2 : (Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1)).card = p - i.1 := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
          (fun t : Fin p ↦ t.1 < i.1)
        rw [Finset.card_univ, Fintype.card_fin, hcard1] at hadd
        omega
      have hs1 : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1),
          (if t.1 < i.1 then (1 : K) else -1) = (i.1 : K) := by
        have hc : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1),
            (if t.1 < i.1 then (1 : K) else -1) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1), (1 : K) :=
          Finset.sum_congr rfl fun t ht ↦ by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]
        rw [hc, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
      have hs2 : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1),
          (if t.1 < i.1 then (1 : K) else -1) = -((p - i.1 : ℕ) : K) := by
        have hc : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1),
            (if t.1 < i.1 then (1 : K) else -1) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1), (-1 : K) :=
          Finset.sum_congr rfl fun t ht ↦ by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]
        rw [hc, Finset.sum_const, hcard2, nsmul_eq_mul, mul_neg_one]
      rw [hs1, hs2]
      have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
      have hle : i.1 ≤ p := Nat.le_of_lt_succ i.2
      rw [Nat.cast_sub hle, hp0]
      push_cast; ring
    exact LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  exact LinearMap.congr_fun hL z

omit [FiniteDimensional K A] in
private lemma hookE_on_W_last (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    derivationExt p (hookE K A) v = 0 := by
  rcases hv with ⟨z, rfl⟩
  have hL : (derivationExt p (hookE K A)).comp (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩) =
      0 := by
    apply TensorProduct.ext'; intro a b
    let M₁ : (⋀[K]^p A) →ₗ[K] (⋀[K]^(p - p) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ derivationExt p (hookE K A)
          (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩ (x ⊗ₜ y)))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    have hM : M₁ = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
      change derivationExt p (hookE K A) (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩
        (exteriorPower.ιMulti K p u ⊗ₜ exteriorPower.ιMulti K (p - p) w)) = 0
      have hi : p + (p - p) = p := by omega
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hi, derivationExt_ιMulti]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have h0 : hookE K A
          ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hi.symm) t) =
          0 := by
        have hcast : Fin.cast hi.symm t = Fin.castAdd (p - p) t := Fin.ext rfl
        simp only [Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
      exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
    exact LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  exact LinearMap.congr_fun hL z

omit [FiniteDimensional K A] in
/-- Helper: any pure wedge `ιMulti p g` whose `s`-entries lie in `A × {0}` and `sᶜ`-entries lie in
`{0} × A` lies in `hookW K A p ⟨s.card, _⟩`. -/
private lemma ιMulti_mem_hookW_of_split (p : ℕ) (g : Fin p → A × A) (s : Finset (Fin p))
    (hs1 : ∀ t ∈ s, (g t).2 = 0) (hs2 : ∀ t ∉ s, (g t).1 = 0) :
    exteriorPower.ιMulti K p g ∈
      hookW K A p ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩ := by
  classical
  set k := s.card
  have hk : k ≤ p := by simpa [k] using Finset.card_le_univ s
  have hsc : sᶜ.card = p - k := by
    have := Finset.card_compl s
    simp only [Fintype.card_fin] at this
    exact this
  let e₁ : Fin k ≃ {t : Fin p // t ∈ s} := s.equivFin.symm
  let e₂ : Fin (p - k) ≃ {t : Fin p // t ∉ s} :=
    ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun t ↦ Finset.mem_compl)
  have hsum : k + (p - k) = p := Nat.add_sub_of_le hk
  let σ : Equiv.Perm (Fin p) :=
    ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  let u : Fin k → A := fun j ↦ (g (e₁ j).1).1
  let w : Fin (p - k) → A := fun j ↦ (g (e₂ j).1).2
  have hfun : g ∘ σ =
      Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm := by
    funext t
    simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]
    generalize Fin.cast hsum.symm t = t'
    refine Fin.addCases ?_ ?_ t'
    · intro j
      have hfin : finSumFinEquiv.symm (Fin.castAdd (p - k) j) = Sum.inl j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, Fin.append_left,
        Function.comp_apply, LinearMap.inl_apply]
      exact Prod.ext rfl (hs1 (e₁ j).1 (e₁ j).2)
    · intro j
      have hfin : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Fin.append_right,
        Function.comp_apply, LinearMap.inr_apply]
      exact Prod.ext (hs2 (e₂ j).1 (e₂ j).2) rfl
  have hperm := (exteriorPower.ιMulti K p).map_perm g σ
  rw [hfun] at hperm
  have hvec : exteriorPower.ιMulti K p g =
      (Equiv.Perm.sign σ) • extProdSummand K A A p ⟨k, Nat.lt_succ_of_le hk⟩
        (exteriorPower.ιMulti K k u ⊗ₜ[K] exteriorPower.ιMulti K (p - k) w) := by
    have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K p g =
        extProdSummand K A A p ⟨k, Nat.lt_succ_of_le hk⟩
          (exteriorPower.ιMulti K k u ⊗ₜ[K] exteriorPower.ιMulti K (p - k) w) := by
      rw [← hperm, extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum]
    calc exteriorPower.ιMulti K p g
        = (1 : ℤˣ) • exteriorPower.ιMulti K p g := (one_smul _ _).symm
      _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • exteriorPower.ιMulti K p g := by
          rw [Int.units_mul_self]
      _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • exteriorPower.ιMulti K p g) := mul_smul _ _ _
      _ = _ := by rw [h1]
  rw [hvec, Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩

omit [FiniteDimensional K A] in
/-- Helper: to prove `T (hookW p i) ≤ S` for a linear map `T` and submodule `S`, it suffices to
check pure tensors `ιMulti i u ⊗ₜ ιMulti (p - i) w`. -/
private lemma hookW_map_le_of_ιMulti (p : ℕ) (i : Fin (p + 1))
    (T : (⋀[K]^p (A × A)) →ₗ[K] (⋀[K]^p (A × A))) (S : Submodule K (⋀[K]^p (A × A)))
    (h : ∀ (u : Fin i.1 → A) (w : Fin (p - i.1) → A),
      T (extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ[K]
        exteriorPower.ιMulti K (p - i.1) w)) ∈ S) :
    ∀ v ∈ hookW K A p i, T v ∈ S := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add]; exact Submodule.add_mem S ih₁ ih₂
  | tmul a b =>
    have ha : a ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K i.1 (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, rfl⟩
      have hb : b ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (p - i.1) (M := A))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨w, rfl⟩; exact h u w
      · rw [TensorProduct.tmul_zero, map_zero, map_zero]; exact zero_mem S
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, map_add, map_add]; exact Submodule.add_mem S hx hy
      · intro c x _ hx
        rw [TensorProduct.tmul_smul, map_smul, map_smul]; exact Submodule.smul_mem S c hx
    · rw [TensorProduct.zero_tmul, map_zero, map_zero]; exact zero_mem S
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul, map_add, map_add]; exact Submodule.add_mem S hx hy
    · intro c x _ hx
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]; exact Submodule.smul_mem S c hx

omit [FiniteDimensional K A] in
private lemma hookE_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : i.1 < p) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookE K A) v ∈ hookW K A p ⟨i.1 + 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookE K A))
    (hookW K A p ⟨i.1 + 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · have h0 : hookE K A (f t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ := Fin.ext rfl
      simp only [f, Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
    rw [(exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)]
    exact zero_mem _
  · let s0 : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have ht_not : t ∉ s0 := by simp [s0, ht]
    have hs0_card : s0.card = i.1 := card_filter_fin_lt p i.1 (le_of_lt hi)
    have hcard : (insert t s0).card = i.1 + 1 := by
      rw [Finset.card_insert_of_notMem ht_not, hs0_card]
    have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
      (Function.update f t (hookE K A (f t))) (insert t s0)
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr0
        · simp [hookE]
        · have hrlt : r.1 < i.1 := (Finset.mem_filter.mp hr0).2
          have hrt : r ≠ t := fun h ↦ ht (h ▸ hrlt)
          have hcast : Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ := Fin.ext rfl
          simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_left,
            LinearMap.inl_apply])
      (fun r hr ↦ by
        have hrt : r ≠ t := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hrge : ¬ r.1 < i.1 := fun h ↦ hr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        have hcast : Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_right,
          LinearMap.inr_apply])
    have heq_idx : (⟨(insert t s0).card, by omega⟩ : Fin (p + 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext hcard
    rwa [heq_idx] at hmem

omit [FiniteDimensional K A] in
private lemma hookF_on_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    derivationExt p (hookF K A) v = 0 := by
  have hL : ∀ v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩,
      derivationExt p (hookF K A) v ∈ (⊥ : Submodule K (⋀[K]^p (A × A))) := by
    refine hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (derivationExt p (hookF K A)) ⊥ ?_
    intro u w
    rw [Submodule.mem_bot]
    have hsum : 0 + (p - 0) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h0 : hookF K A
        ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
          Fin.cast hsum.symm) t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.natAdd 0 ⟨t.1, by omega⟩ := Fin.ext (by simp)
      simp only [Function.comp_apply, hcast, Fin.append_right, hookF, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero]
    exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
  exact (Submodule.mem_bot K).mp (hL v hv)

omit [FiniteDimensional K A] in
private lemma hookF_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookF K A) v ∈ hookW K A p ⟨i.1 - 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookF K A))
    (hookW K A p ⟨i.1 - 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · let s0 : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have ht_mem : t ∈ s0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hs0_card : s0.card = i.1 := card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)
    have hcard : (s0.erase t).card = i.1 - 1 := by
      rw [Finset.card_erase_of_mem ht_mem, hs0_card]
    have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
      (Function.update f t (hookF K A (f t))) (s0.erase t)
      (fun r hr ↦ by
        have hrt : r ≠ t := Finset.ne_of_mem_erase hr
        have hrlt : r.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        have hcast : Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ := Fin.ext rfl
        simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_left,
          LinearMap.inl_apply])
      (fun r hr ↦ by
        by_cases hrt : r = t
        · subst hrt; simp [hookF]
        · have hrge : ¬ r.1 < i.1 := fun h ↦ hr
            (Finset.mem_erase.mpr ⟨hrt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          have hcast : Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_right,
            LinearMap.inr_apply])
    have heq_idx : (⟨(s0.erase t).card, by omega⟩ : Fin (p + 1)) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext hcard
    rwa [heq_idx] at hmem
  · have h0 : hookF K A (f t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [f, Function.comp_apply, hcast, Fin.append_right, hookF, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero]
    rw [(exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)]
    exact zero_mem _

omit [FiniteDimensional K A] in
private lemma hookExtE_on_W_pos (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    extMap p (hookE K A) v = 0 := by
  have hp : 0 < p := by have := i.2; omega
  have hL : ∀ v ∈ hookW K A p i, extMap p (hookE K A) v ∈ (⊥ : Submodule K (⋀[K]^p (A × A))) := by
    refine hookW_map_le_of_ιMulti p i (extMap p (hookE K A)) ⊥ ?_
    intro u w
    rw [Submodule.mem_bot]
    have hsum : i.1 + (p - i.1) = p := by have := i.2; omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, extMap,
      exteriorPower.map_apply_ιMulti]
    have h0 : hookE K A
        ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
          Fin.cast hsum.symm) ⟨0, hp⟩) = 0 := by
      have hcast : Fin.cast hsum.symm (⟨0, hp⟩ : Fin p) =
          Fin.castAdd (p - i.1) ⟨0, hi⟩ := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
    exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp⟩ h0
  exact (Submodule.mem_bot K).mp (hL v hv)

omit [FiniteDimensional K A] in
private lemma hookExtE_maps_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    extMap p (hookE K A) v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
  refine hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (extMap p (hookE K A))
    (hookW K A p ⟨p, Nat.lt_succ_self p⟩) (fun u w ↦ ?_) v hv
  have hsum : 0 + (p - 0) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, extMap,
    exteriorPower.map_apply_ιMulti]
  have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
    (hookE K A ∘ Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
      Fin.cast hsum.symm)
    Finset.univ (fun _ _ ↦ by simp [hookE]) (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  have heq_idx : (⟨(Finset.univ : Finset (Fin p)).card, by simp⟩ : Fin (p + 1)) =
      ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp)
  rwa [heq_idx] at hmem

omit [FiniteDimensional K A] in
private lemma hookCasimir_preserves_W (p : ℕ) [CharP K p] (i : Fin (p + 1))
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    hookCasimir K A p v ∈ hookW K A p i := by
  change (4 : K) • (derivationExt p (hookF K A) (derivationExt p (hookE K A) v)) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) ∈ hookW K A p i
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.smul_mem _ _ ?_
    by_cases hip : i.1 < p
    · have he := hookE_maps_W p i hip hv
      have hf := hookF_maps_W p ⟨i.1 + 1, by omega⟩ (by change 0 < i.1 + 1; omega) he
      have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp)
      rwa [hidx] at hf
    · have hip_eq : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by dsimp only; have := i.2; omega)
      subst hip_eq
      rw [hookE_on_W_last p hv, map_zero]
      exact zero_mem _
  · rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)

omit [FiniteDimensional K A] in
private lemma hookCasimir_on_W_zero (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    hookCasimir K A p v = 0 := by
  rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]
  change (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) = 0
  rw [hookF_on_W_zero p hv, map_zero, smul_zero, hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]
  simp [hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]

omit [FiniteDimensional K A] in
private lemma hookCasimir_on_W_last (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    hookCasimir K A p v = 0 := by
  change (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) = 0
  rw [hookE_on_W_last p hv, map_zero, smul_zero, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]
  have h2p : ((2 * p : ℕ) : K) = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
  simp [h2p, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]

omit [FiniteDimensional K A] in
private lemma hook_four_fe_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) =
      hookCasimir K A p v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v := by
  have hC : hookCasimir K A p v =
      (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
        derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) := rfl
  rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv, smul_smul] at hC
  have hsc : (((2 * i.1 : ℕ) : K) + 2) * ((2 * i.1 : ℕ) : K) = ((4 * i.1 * (i.1 + 1) : ℕ) : K) := by
    push_cast; ring
  rw [hsc] at hC
  exact eq_sub_of_add_eq hC.symm

omit [FiniteDimensional K A] in
private lemma hook_four_ef_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) (hi : 0 < i.1)
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) =
      hookCasimir K A p v - ((4 * (i.1 - 1) * i.1 : ℕ) : K) • v := by
  have hC : hookCasimir K A p v =
      (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
        derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) := by
    rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]; rfl
  rw [hookH_on_W p i hv, ← sub_smul, map_smul, hookH_on_W p i hv, smul_smul] at hC
  have hsc : (((2 * i.1 : ℕ) : K) - 2) * ((2 * i.1 : ℕ) : K) =
      ((4 * (i.1 - 1) * i.1 : ℕ) : K) := by
    simp only [Nat.cast_mul, Nat.cast_sub hi]; push_cast; ring
  rw [hsc] at hC
  exact eq_sub_of_add_eq hC.symm

/-- Invertible factor `U = ∑_{j=0}^{p-2} ((j+1)!)⁻¹ e^j` in `D_P = e * U + extMap p (hookE)`. -/
private noncomputable def hookU (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 1), (((j + 1).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j

private lemma fact_cast_ne_zero_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {j : ℕ} (hj : j < p) : (j.factorial : K) ≠ 0 := by
  have hndvd : ¬ p ∣ j.factorial := by
    induction j with
    | zero => exact (Fact.out : p.Prime).not_dvd_one
    | succ k ihk =>
      rw [Nat.factorial_succ]
      intro hdvd
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
      · have hle := Nat.le_of_dvd (Nat.succ_pos k) h1
        omega
      · exact ihk (by omega) h2
  intro h0
  exact hndvd ((CharP.cast_eq_zero_iff K p j.factorial).mp h0)

omit [FiniteDimensional K A] in
private lemma hookDP_decomp (p : ℕ) [Fact p.Prime] [CharP K p] :
    extMap p (1 + hookE K A) - 1 =
      derivationExt p (hookE K A) * hookU K A p + extMap p (hookE K A) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hE2 : hookE K A ^ 2 = 0 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  have hU_mul : derivationExt p (hookE K A) * hookU K A p =
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j := by
    simp only [hookU, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [mul_smul_comm, ← pow_succ']
  rw [hU_mul]
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  have h1 : extMap p (1 + hookE K A) (exteriorPower.ιMulti K p v) =
      ∑ S : Finset (Fin p),
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    rw [extMap, exteriorPower.map_apply_ιMulti]
    have hadd : ((1 + hookE K A : Module.End K (A × A)) ∘ v) = (fun i ↦ hookE K A (v i)) + v := by
      funext i; simp [add_comm]
    rw [hadd]
    exact (exteriorPower.ιMulti K p).toMultilinearMap.map_add_univ (fun i ↦ hookE K A (v i)) v
  have hpart : ∑ S : Finset (Fin p),
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      ∑ j ∈ Finset.range (p + 1), ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin p))))
      (t := Finset.range (p + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
      (f := fun S ↦ exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext S; simp [Finset.mem_powersetCard]
  have h0 : ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard 0,
      exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      exteriorPower.ιMulti K p v := by
    simp [Finset.powersetCard_zero]
  have hp_top : ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard p,
      exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      extMap p (hookE K A) (exteriorPower.ιMulti K p v) := by
    have hpc : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), by rintro rfl; simp⟩
    rw [hpc, Finset.sum_singleton, extMap, exteriorPower.map_apply_ιMulti]
    simp; rfl
  have hmid : ∑ j ∈ Finset.Ico 1 p,
        ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
          exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) •
        ((derivationExt p (hookE K A)) ^ j) (exteriorPower.ιMulti K p v) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hlt : j < p := (Finset.mem_Ico.mp hj).2
      rw [derivationExt_pow_of_sq_zero p hE2 j v, smul_smul,
        inv_mul_cancel₀ (fact_cast_ne_zero_of_lt_prime (K := K) p hlt), one_smul]
  have hset : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsub_range : ∑ j ∈ Finset.range p,
      ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      exteriorPower.ιMulti K p v +
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) •
        ((derivationExt p (hookE K A)) ^ j) (exteriorPower.ιMulti K p v) := by
    rw [hset, Finset.sum_insert (by simp), h0, hmid]
  rw [h1, hpart, Finset.sum_range_succ, hp_top, hsub_range]
  abel

/-- Partial Casimir annihilating polynomial `Q_m(X) = X^2 * ∏_{k=2}^m (X - c(k))`. -/
private noncomputable def hookQ (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  Polynomial.X ^ 2 * ∏ k ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C (hookCasEig K k))

omit [FiniteDimensional K A] in
private lemma hookQ_annihilates_W (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, (hm : m ≤ (p - 1) / 2) →
      (∀ v ∈ hookW K A p ⟨m, by omega⟩, Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) ∧
      (∀ v ∈ hookW K A p ⟨p - m, by omega⟩,
        Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) := by
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  let e := derivationExt p (hookE K A)
  let f := derivationExt p (hookF K A)
  let h := derivationExt p (hookH K A)
  let C := hookCasimir K A p
  obtain ⟨_, _, _, hC_alt, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have hcomm_e : ∀ q : Polynomial K, Commute (Polynomial.aeval C q) e := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute (C ^ n) e := hCe.pow_left n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  have hcomm_f : ∀ q : Polynomial K, Commute (Polynomial.aeval C q) f := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute (C ^ n) f := hCf.pow_left n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  intro m
  induction m with
  | zero =>
    intro _
    have hQ0 : hookQ K 0 = Polynomial.X ^ 2 := by simp [hookQ]
    rw [hQ0, map_pow, Polynomial.aeval_X]
    constructor
    · intro v hv
      rw [sq, Module.End.mul_apply, hookCasimir_on_W_zero p hv, map_zero]
    · intro v hv
      have hidx : (⟨p - 0, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp)
      rw [hidx] at hv
      rw [sq, Module.End.mul_apply, hookCasimir_on_W_last p hv, map_zero]
  | succ m ihm =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      have hQ1 : hookQ K 1 = Polynomial.X ^ 2 := by simp [hookQ]
      rw [hQ1, map_pow, Polynomial.aeval_X]
      constructor
      · intro v hv
        have hC_ef : C v = (4 : K) • e (f v) := by
          dsimp only [C]; rw [hC_alt]
          change (4 : K) • e (f v) + h (h v - (2 : K) • v) = _
          rw [hookH_on_W p ⟨1, by omega⟩ hv]
          simp
        rw [sq, Module.End.mul_apply, hC_ef, map_smul,
          ← Module.End.mul_apply, hCe.eq, Module.End.mul_apply]
        have hf0 : f v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩ := by
          have := hookF_maps_W p ⟨1, by omega⟩ (by change 0 < 1; omega) hv
          simpa using this
        rw [hookCasimir_on_W_zero p hf0, map_zero, smul_zero]
      · intro v hv
        have hC_fe : C v = (4 : K) • f (e v) := by
          change (4 : K) • f (e v) + h (h v + (2 : K) • v) = _
          rw [hookH_on_W p ⟨p - 1, by omega⟩ hv]
          have hzero : ((2 * (p - 1) : ℕ) : K) + 2 = 0 := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero K p]
            push_cast; ring
          rw [← add_smul, hzero, zero_smul, map_zero, add_zero]
        rw [sq, Module.End.mul_apply, hC_fe, map_smul,
          ← Module.End.mul_apply, hCf.eq, Module.End.mul_apply]
        have hep : e v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
          have := hookE_maps_W p ⟨p - 1, by omega⟩ (by change p - 1 < p; omega) hv
          have hidx : (⟨p - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        rw [hookCasimir_on_W_last p hep, map_zero, smul_zero]
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
      have hQstep : hookQ K (m + 1) =
          hookQ K m * (Polynomial.X - Polynomial.C (hookCasEig K (m + 1))) := by
        simp only [hookQ, hIcc, Finset.prod_insert hnot]; ring
      rw [hQstep, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      have hih := ihm (by omega)
      constructor
      · intro v hv
        have hC_sub : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • e (f v) := by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          dsimp only [C]; rw [hC_alt]
          change (4 : K) • e (f v) + h (h v - (2 : K) • v) - hookCasEig K (m + 1) • v = _
          rw [hookH_on_W p ⟨m + 1, by omega⟩ hv, ← sub_smul, map_smul,
            hookH_on_W p ⟨m + 1, by omega⟩ hv, smul_smul, add_sub_assoc, ← sub_smul]
          have hsc : (((2 * (m + 1) : ℕ) : K) - 2) * ((2 * (m + 1) : ℕ) : K) -
              hookCasEig K (m + 1) = 0 := by
            simp only [hookCasEig, Nat.add_sub_cancel]; push_cast; ring
          dsimp only
          rw [hsc, zero_smul, add_zero]
        rw [Module.End.mul_apply, hC_sub, map_smul,
          ← Module.End.mul_apply, (hcomm_e (hookQ K m)).eq, Module.End.mul_apply]
        have hfm : f v ∈ hookW K A p ⟨m, by omega⟩ := by
          have := hookF_maps_W p ⟨m + 1, by omega⟩ (by change 0 < m + 1; omega) hv
          simpa using this
        rw [hih.1 (f v) hfm, map_zero, smul_zero]
      · intro v hv
        have hC_sub : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • f (e v) := by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          change (4 : K) • f (e v) + h (h v + (2 : K) • v) - hookCasEig K (m + 1) • v = _
          rw [hookH_on_W p ⟨p - (m + 1), by omega⟩ hv, ← add_smul, map_smul,
            hookH_on_W p ⟨p - (m + 1), by omega⟩ hv, smul_smul, add_sub_assoc, ← sub_smul]
          have hsc : (((2 * (p - (m + 1)) : ℕ) : K) + 2) * ((2 * (p - (m + 1)) : ℕ) : K) -
              hookCasEig K (m + 1) = 0 := by
            have hle : m + 1 ≤ p := by omega
            simp only [hookCasEig, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub hle,
              CharP.cast_eq_zero K p]
            push_cast; ring
          dsimp only
          rw [hsc, zero_smul, add_zero]
        rw [Module.End.mul_apply, hC_sub, map_smul,
          ← Module.End.mul_apply, (hcomm_f (hookQ K m)).eq, Module.End.mul_apply]
        have hem : e v ∈ hookW K A p ⟨p - m, by omega⟩ := by
          have := hookE_maps_W p ⟨p - (m + 1), by omega⟩ (by change p - (m + 1) < p; omega) hv
          have hidx : (⟨p - (m + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p - m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        rw [hih.2 (e v) hem, map_zero, smul_zero]

private lemma hookCasEig_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 ((p - 1) / 2)) :
    hookCasEig K k ≠ 0 := by
  rw [Finset.mem_Icc] at hk
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hkne : (k : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p k).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hk1ne : ((k - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p (k - 1)).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero h4ne hkne) hk1ne

private lemma hookCasEig_injective (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 2 ((p - 1) / 2)) (hk₂ : k₂ ∈ Finset.Icc 2 ((p - 1) / 2))
    (heq : hookCasEig K k₁ = hookCasEig K k₂) : k₁ = k₂ := by
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hsub0 : (4 : K) * (((k₁ : K) - (k₂ : K)) * ((k₁ : K) + (k₂ : K) - 1)) = 0 := by
    have h1 : hookCasEig K k₁ - hookCasEig K k₂ = 0 := sub_eq_zero.mpr heq
    simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k₁),
      Nat.cast_sub (by omega : 1 ≤ k₂), Nat.cast_one] at h1
    linear_combination h1
  have hprod0 := (mul_eq_zero.mp hsub0).resolve_left h4ne
  rcases mul_eq_zero.mp hprod0 with hdiff | hsum
  · rcases le_total k₂ k₁ with hle | hle
    · have hcast : ((k₁ - k₂ : ℕ) : K) = 0 := by rw [Nat.cast_sub hle]; exact hdiff
      have hdvd := (CharP.cast_eq_zero_iff K p (k₁ - k₂)).mp hcast
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hcast : ((k₂ - k₁ : ℕ) : K) = 0 := by
        rw [Nat.cast_sub hle]; linear_combination -hdiff
      have hdvd := (CharP.cast_eq_zero_iff K p (k₂ - k₁)).mp hcast
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  · exfalso
    have hcast : ((k₁ + k₂ - 1 : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k₁ + k₂), Nat.cast_add, Nat.cast_one]; exact hsum
    have hdvd := (CharP.cast_eq_zero_iff K p (k₁ + k₂ - 1)).mp hcast
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Casimir `C` commutes with `x_P` and `D_P`, `hookCasPoly p` is pairwise coprime, and its
product annihilates `C`. -/
private lemma hook_casimir_annihilates (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (x : Module.End K A) :
    let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
    let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
    let C : Module.End K (⋀[K]^p (A × A)) := hookCasimir K A p
    Commute xP C ∧ Commute DP C ∧
    Pairwise (fun i j : HookIdx p ↦ IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) ∧
    Polynomial.aeval C (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
  let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
  let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  let C : Module.End K (⋀[K]^p (A × A)) := hookCasimir K A p
  have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
  have hxF : Commute (hookF K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookF]
  have hxH : Commute (hookH K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookH]
  have hx_e : Commute xP (derivationExt p (hookE K A)) := (commute_derivationExt_extMap p hxE).symm
  have hx_f : Commute xP (derivationExt p (hookF K A)) := (commute_derivationExt_extMap p hxF).symm
  have hx_h : Commute xP (derivationExt p (hookH K A)) := (commute_derivationExt_extMap p hxH).symm
  have hxC : Commute xP C := by
    have hfe : Commute xP ((4 : K) • (derivationExt p (hookF K A) * derivationExt p (hookE K A))) :=
      (hx_f.mul_right hx_e).smul_right (4 : K)
    have hh2 : Commute xP (derivationExt p (hookH K A) *
        (derivationExt p (hookH K A) + (2 : K) • 1)) :=
      hx_h.mul_right (hx_h.add_right ((Commute.one_right xP).smul_right (2 : K)))
    exact hfe.add_right hh2
  have hDC : Commute DP C := by
    rw [show DP = derivationExt p (hookE K A) * hookU K A p + extMap p (hookE K A) from
      hookDP_decomp p]
    have hCe : Commute (derivationExt p (hookE K A)) C :=
      (hook_sl2_ext (K := K) (A := A) p).2.2.2.2.1.symm
    have hCU : Commute (hookU K A p) C := by
      simp only [hookU]
      refine Commute.sum_left _ _ _ fun j _ ↦ (hCe.pow_left j).smul_left _
    have hCextE : Commute (extMap p (hookE K A)) C := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
      have hv : v = ∑ i : Fin (p + 1), hookProj K A p i v := by
        have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
        simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
      change extMap p (hookE K A) (C v) = C (extMap p (hookE K A) v)
      conv_lhs => rw [hv, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_mem := hookProj_mem_W (K := K) (A := A) p i v
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
        subst hi_eq
        rw [hookCasimir_on_W_zero p hi_mem, map_zero,
          hookCasimir_on_W_last p (hookExtE_maps_W_zero p hi_mem)]
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        rw [hookExtE_on_W_pos p i hpos (hookCasimir_preserves_W p i hi_mem),
          hookExtE_on_W_pos p i hpos hi_mem, map_zero]
    exact (hCe.mul_left hCU).add_left hCextE
  have hcop : Pairwise (fun i j : HookIdx p ↦
      IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some k =>
        have hne := hookCasEig_ne_zero (K := K) p hp_odd k.2
        have h1 : IsCoprime (Polynomial.X : Polynomial K)
            (Polynomial.X - Polynomial.C (hookCasEig K k.1)) :=
          ⟨Polynomial.C (hookCasEig K k.1)⁻¹, -Polynomial.C (hookCasEig K k.1)⁻¹, by
            have hmul :
                Polynomial.C (hookCasEig K k.1)⁻¹ * Polynomial.C (hookCasEig K k.1) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hne, map_one]
            linear_combination hmul⟩
        exact h1.pow_left
    | some k₁ =>
      cases j with
      | none =>
        have hne := hookCasEig_ne_zero (K := K) p hp_odd k₁.2
        have h1 : IsCoprime (Polynomial.X : Polynomial K)
            (Polynomial.X - Polynomial.C (hookCasEig K k₁.1)) :=
          ⟨Polynomial.C (hookCasEig K k₁.1)⁻¹, -Polynomial.C (hookCasEig K k₁.1)⁻¹, by
            have hmul :
                Polynomial.C (hookCasEig K k₁.1)⁻¹ * Polynomial.C (hookCasEig K k₁.1) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hne, map_one]
            linear_combination hmul⟩
        exact h1.pow_left.symm
      | some k₂ =>
        have hkne : k₁.1 ≠ k₂.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
        have hne : hookCasEig K k₂.1 - hookCasEig K k₁.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hkne (hookCasEig_injective p hp_odd k₁.2 k₂.2 h.symm)
        refine ⟨Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹,
          -Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹, ?_⟩
        dsimp only [hookCasPoly]
        have hmul : Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹ *
            (Polynomial.C (hookCasEig K k₂.1) - Polynomial.C (hookCasEig K k₁.1)) = 1 := by
          rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
        linear_combination hmul
  have hann : Polynomial.aeval C (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
    have hprod_eq : ∏ i : HookIdx p, hookCasPoly K p i = hookQ K ((p - 1) / 2) := by
      rw [Fintype.prod_option]
      simp only [hookCasPoly, hookQ]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.Icc 2 ((p - 1) / 2))]
    rw [hprod_eq]
    have hdiv : ∀ m : ℕ, m ≤ (p - 1) / 2 → hookQ K m ∣ hookQ K ((p - 1) / 2) := fun m hm ↦ by
      simp only [hookQ]
      refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
      exact Finset.Icc_subset_Icc_right hm
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
      have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
      simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
    rw [hv, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_mem := hookProj_mem_W (K := K) (A := A) p j v
    by_cases hj : j.1 ≤ (p - 1) / 2
    · obtain ⟨q, hq⟩ := hdiv j.1 hj
      rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      have hidx : (⟨j.1, by omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd j.1 hj).1 _ (hidx.symm ▸ hj_mem),
        map_zero]
    · have hj' : p - j.1 ≤ (p - 1) / 2 := by
        obtain ⟨t, ht⟩ := hp_odd
        have := j.2; omega
      obtain ⟨q, hq⟩ := hdiv (p - j.1) hj'
      rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      have hidx : (⟨p - (p - j.1), by omega⟩ : Fin (p + 1)) = j :=
        Fin.ext (by dsimp only; have := j.2; omega)
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - j.1) hj').2 _ (hidx.symm ▸ hj_mem),
        map_zero]
  exact ⟨hxC, hDC, hcop, hann⟩

/-- Helper: abstract `sdimSP` and `(p - 1)`-layer vanishing for a single Jordan chain of even
length `m < p - 1` built over `(W, g)` with `DM = eM * (1 + eM * Q)`. -/
private lemma hook_chain_sdimSP {W M : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hm2 : 2 ≤ m) (hmp : m < p - 1) (hmev : Even m)
    {g : Module.End K W} (hg : IsUnipotent g)
    {eM DM xM Q : Module.End K M} (hcomm : Commute DM xM)
    (hQe : Commute Q eM) (hDM : DM = eM * (1 + eM * Q))
    (Φ : (Fin m → W) ≃ₗ[K] M)
    (hΦx : ∀ c, Φ (LinearMap.piMap (fun _ : Fin m ↦ g) c) = xM (Φ c))
    (hΦe : ∀ c, Φ (fun t : Fin m ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) =
      eM (Φ c)) :
    (∀ c : ℕ, blockCount (bottomLayerMap DM xM hcomm (p - 1)) c = 0) ∧
    sdimSP p DM xM hcomm = -sdim p xM := by
  let S : Module.End K (Fin m → W) :=
    { toFun := fun c t ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0
      map_add' := fun c₁ c₂ ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h]
      map_smul' := fun r c ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h] }
  let G : Module.End K (Fin m → W) := LinearMap.piMap (fun _ : Fin m ↦ g)
  have hΦS : ∀ c, Φ (S c) = eM (Φ c) := hΦe
  have hΦG : ∀ c, Φ (G c) = xM (Φ c) := hΦx
  have hSG : Commute S G := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro c; funext t
    change (if h : 0 < t.1 then g (c ⟨t.1 - 1, by omega⟩) else 0) =
      g (if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0)
    by_cases h : 0 < t.1 <;> simp [h]
  have hSpow : ∀ (j : ℕ) (c : Fin m → W) (t : Fin m),
      (S ^ j) c t = if h : j ≤ t.1 then c ⟨t.1 - j, by omega⟩ else 0 := fun j ↦ by
    induction j with
    | zero => intro c t; simp
    | succ j ihj =>
      intro c t
      rw [pow_succ', Module.End.mul_apply]
      change (if h : 0 < t.1 then (S ^ j) c ⟨t.1 - 1, by omega⟩ else 0) = _
      by_cases ht0 : 0 < t.1
      · simp only [ht0, ↓reduceDIte, ihj]
        by_cases hj : j + 1 ≤ t.1
        · have hj1 : j ≤ t.1 - 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp only; omega))
        · have hj1 : ¬ j ≤ t.1 - 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
      · have hj : ¬ j + 1 ≤ t.1 := by omega
        simp only [ht0, hj, ↓reduceDIte]
  have hSm : S ^ m = 0 := by
    apply LinearMap.ext; intro c; funext t
    rw [hSpow]; have hnot : ¬ m ≤ t.1 := by omega
    simp [hnot]
  have heM_pow : ∀ (j : ℕ) (c : Fin m → W), Φ ((S ^ j) c) = (eM ^ j) (Φ c) := fun j ↦ by
    induction j with
    | zero => intro c; simp
    | succ j ihj =>
      intro c
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hΦS, ihj]
  have heMm : eM ^ m = 0 := by
    apply LinearMap.ext; intro v
    have h1 := heM_pow m (Φ.symm v)
    rw [hSm, LinearMap.zero_apply, map_zero, Φ.apply_symm_apply] at h1
    exact h1.symm
  -- `U = 1 + eM * Q` is a unit commuting with `eM`.
  let U : Module.End K M := 1 + eM * Q
  let N : Module.End K M := -(eM * Q)
  have hNe : Commute N eM := by
    have : Commute (eM * Q) eM := (Commute.refl eM).mul_left hQe
    exact this.neg_left
  have hUe : Commute U eM := (Commute.one_left eM).add_left ((Commute.refl eM).mul_left hQe)
  have hNm : N ^ m = 0 := by
    have h1 : (eM * Q) ^ m = eM ^ m * Q ^ m := hQe.symm.mul_pow m
    rw [show N = (-1 : K) • (eM * Q) by simp [N], smul_pow, h1, heMm, zero_mul, smul_zero]
  let V : Module.End K M := ∑ r ∈ Finset.range m, N ^ r
  have hUV : U * V = 1 := by
    have hU_eq : U = 1 - N := by simp [U, N]
    rw [hU_eq, show (1 - N) * V = V - N * V by rw [sub_mul, one_mul]]
    have htele : ∀ n : ℕ, (∑ r ∈ Finset.range n, N ^ r) - N * (∑ r ∈ Finset.range n, N ^ r) =
        1 - N ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ← pow_succ']
        have h1 : (∑ r ∈ Finset.range n, N ^ r) + N ^ n -
            (N * ∑ r ∈ Finset.range n, N ^ r + N ^ (n + 1)) =
            ((∑ r ∈ Finset.range n, N ^ r) - N * ∑ r ∈ Finset.range n, N ^ r) +
              (N ^ n - N ^ (n + 1)) := by abel
        rw [h1, ihn]; abel
    rw [htele m, hNm, sub_zero]
  have hVU : V * U = 1 := by
    have hcommV : Commute N V := Commute.sum_right _ _ _ fun r _ ↦ Commute.pow_right rfl r
    have hcommUV : Commute U V := by
      rw [show U = 1 - N by simp [U, N]]
      exact (Commute.one_left V).sub_left hcommV
    rw [← hcommUV.eq, hUV]
  have hUV_comm : Commute U V := by rw [Commute, SemiconjBy, hUV, hVU]
  -- `ker DM = ker eM` and `range (DM^j) = range (eM^j)`, so `BottomLayer DM c ≃ₗ BottomLayer eM c`.
  have hDM_U : DM = U * eM := by rw [hDM]; exact hUe.eq.symm
  have hker_eq : LinearMap.ker DM = LinearMap.ker eM := by
    ext v; simp only [LinearMap.mem_ker, hDM_U, Module.End.mul_apply]
    constructor
    · intro h0
      have h1 := congrArg V h0
      rw [← Module.End.mul_apply, hVU, Module.End.one_apply, map_zero] at h1
      exact h1
    · intro h0; rw [h0, map_zero]
  have hrng_eq : ∀ j : ℕ, LinearMap.range (DM ^ j) = LinearMap.range (eM ^ j) := fun j ↦ by
    have hpow : DM ^ j = eM ^ j * U ^ j := by rw [hDM]; exact hUe.symm.mul_pow j
    rw [hpow]
    ext v; simp only [LinearMap.mem_range, Module.End.mul_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨(U ^ j) w, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(V ^ j) w, ?_⟩
      rw [← Module.End.mul_apply (U ^ j) (V ^ j), ← hUV_comm.mul_pow, hUV, one_pow,
        Module.End.one_apply]
  have heM_xM : Commute eM xM := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    have h1 := congrArg Φ (LinearMap.congr_fun hSG.eq (Φ.symm v))
    simp only [Module.End.mul_apply] at h1 ⊢
    rw [hΦS, hΦG, hΦG, hΦS, Φ.apply_symm_apply] at h1
    exact h1
  have hbl_DM_eM : ∀ c : ℕ, ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer eM c,
      ∀ z, e (bottomLayerMap DM xM hcomm c z) = bottomLayerMap eM xM heM_xM c (e z) := by
    intro c
    have hnum : layerNum DM c = layerNum eM c := by simp [layerNum, hker_eq, hrng_eq]
    let eNum : layerNum DM c ≃ₗ[K] layerNum eM c := LinearEquiv.ofEq _ _ hnum
    have hden : (layerDen DM c).map eNum.toLinearMap = layerDen eM c := by
      ext ⟨v, hv⟩
      constructor
      · rintro ⟨⟨w, hw⟩, hmem, heq⟩
        have hvw : w = v := congrArg Subtype.val heq; subst hvw
        exact ⟨by rw [← hker_eq]; exact hmem.1, by rw [← hrng_eq c]; exact hmem.2⟩
      · intro hmem
        refine ⟨⟨v, by rw [hnum]; exact hv⟩,
          ⟨by rw [hker_eq]; exact hmem.1, by rw [hrng_eq c]; exact hmem.2⟩, rfl⟩
    let eQ' : BottomLayer DM c ≃ₗ[K] BottomLayer eM c :=
      Submodule.Quotient.equiv (layerDen DM c) (layerDen eM c) eNum hden
    refine ⟨eQ', fun z ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rfl
  -- Compute `BottomLayer S c` for every `c ≥ 1`.
  have hkerS : ∀ x : Fin m → W, x ∈ LinearMap.ker S ↔ ∀ t : Fin m, t.1 + 1 < m → x t = 0 := by
    intro x
    rw [LinearMap.mem_ker]
    constructor
    · intro h0 t ht
      have h := congrFun h0 ⟨t.1 + 1, ht⟩
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, show 0 < t.1 + 1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Pi.zero_apply] at h
      exact h
    · intro hx; funext t
      change (if h : 0 < t.1 then x ⟨t.1 - 1, by omega⟩ else 0) = 0
      split_ifs with h
      · exact hx ⟨t.1 - 1, by omega⟩ (by dsimp only; omega)
      · rfl
  have hrngS : ∀ (j : ℕ) (x : Fin m → W),
      x ∈ LinearMap.range (S ^ j) ↔ ∀ t : Fin m, t.1 < j → x t = 0 := by
    intro j x
    constructor
    · rintro ⟨c, rfl⟩ t ht
      rw [hSpow]; simp [not_le.mpr ht]
    · intro hx
      refine ⟨fun t ↦ if h : t.1 + j < m then x ⟨t.1 + j, h⟩ else 0, ?_⟩
      funext t
      rw [hSpow]
      by_cases hj : j ≤ t.1
      · simp only [hj, ↓reduceDIte, Nat.sub_add_cancel hj, t.2]
      · simp only [hj, ↓reduceDIte]
        exact (hx t (by omega)).symm
  have hsub_ne : ∀ c : ℕ, 1 ≤ c → c ≠ m → Subsingleton (BottomLayer S c) := by
    intro c hc1 hcm
    refine ⟨fun a b ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
    rw [Submodule.Quotient.eq]
    change u - v ∈ LinearMap.ker S ⊓ LinearMap.range (S ^ c)
    refine ⟨Submodule.sub_mem _ hu.1 hv.1, ?_⟩
    by_cases hlt : c < m
    · change u - v ∈ LinearMap.range (S ^ c)
      rw [hrngS]
      intro t ht
      have hmem := (hkerS (u - v)).mp (Submodule.sub_mem _ hu.1 hv.1)
      exact hmem t (by omega)
    · have hu0 : u = 0 := by
        have := (hrngS (c - 1) u).mp hu.2
        funext t; exact this t (by omega)
      have hv0 : v = 0 := by
        have := (hrngS (c - 1) v).mp hv.2
        funext t; exact this t (by omega)
      rw [hu0, hv0, sub_self]; exact zero_mem _
  have hbl_m : ∃ e : BottomLayer S m ≃ₗ[K] W,
      ∀ z, e (bottomLayerMap S G hSG m z) = g (e z) := by
    have hden_bot : layerDen S m = ⊥ := by
      ext ⟨u, hu⟩
      simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hSm, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hsingle_mem : ∀ w : W, Pi.single lastIdx w ∈ layerNum S m := fun w ↦
      Submodule.mem_inf.mpr
        ⟨(hkerS _).mpr fun t ht ↦ Pi.single_eq_of_ne (M := fun _ : Fin m ↦ W)
          (show t ≠ lastIdx from fun h ↦ by
            have := congrArg Fin.val h; dsimp [lastIdx] at this; omega) w,
        (hrngS (m - 1) _).mpr fun t ht ↦ Pi.single_eq_of_ne (M := fun _ : Fin m ↦ W)
          (show t ≠ lastIdx from fun h ↦ by
            have := congrArg Fin.val h; dsimp [lastIdx] at this; omega) w⟩
    let eNumW : layerNum S m ≃ₗ[K] W :=
      LinearEquiv.ofLinearMap
        { toFun := fun u ↦ u.1 lastIdx
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        { toFun := fun w ↦ ⟨Pi.single lastIdx w, hsingle_mem w⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp [Pi.single_add])
          map_smul' := fun r w ↦ Subtype.ext (by simp [Pi.single_smul]) }
        (LinearMap.ext fun w ↦ by simp)
        (LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| funext fun t ↦ by
          change Pi.single (M := fun _ : Fin m ↦ W) lastIdx (u lastIdx) t = u t
          by_cases ht : t = lastIdx
          · subst ht; simp
          · rw [Pi.single_eq_of_ne ht]
            have hlt : t.1 + 1 < m := by
              have hne : t.1 ≠ m - 1 := fun h ↦ ht (Fin.ext h)
              omega
            exact ((hkerS u).mp hu.1 t hlt).symm)
    let eQ : BottomLayer S m ≃ₗ[K] W := (Submodule.quotEquivOfEqBot _ hden_bot).trans eNumW
    refine ⟨eQ, fun z ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    rfl
  -- Assemble both conclusions.
  have hbl_DM_S : ∀ c : ℕ, ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer S c,
      ∀ z, e (bottomLayerMap DM xM hcomm c z) = bottomLayerMap S G hSG c (e z) := fun c ↦ by
    obtain ⟨e1, he1⟩ := hbl_DM_eM c
    let e2 : BottomLayer S c ≃ₗ[K] BottomLayer eM c := bottomLayerEquiv S eM Φ hΦe c
    refine ⟨e1.trans e2.symm, fun z ↦ ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [he1 z]
    apply e2.injective
    rw [e2.apply_symm_apply]
    have hmap := bottomLayerEquiv_map hSG heM_xM Φ hΦe hΦx c (e2.symm (e1 z))
    rw [e2.apply_symm_apply] at hmap
    exact hmap.symm
  constructor
  · intro c
    obtain ⟨e, he⟩ := hbl_DM_S (p - 1)
    have _ : Subsingleton (BottomLayer S (p - 1)) := hsub_ne (p - 1) (by omega) (by omega)
    rw [blockCount_conj' _ _ e he c]
    exact blockCount_of_subsingleton _ c
  · rw [sdimSP, Finset.sum_eq_single m]
    · obtain ⟨e1, he1⟩ := hbl_DM_S m
      obtain ⟨e2, he2⟩ := hbl_m
      have hs1 : sdim p (bottomLayerMap DM xM hcomm m) = sdim p g :=
        OddPBarrier.sdim_conj p _ _ (e1.trans e2) fun z ↦ by
          simp only [LinearEquiv.trans_apply, he1, he2]
      have hsx : sdim p xM = (m : ZMod p) * sdim p g := by
        rw [← OddPBarrier.sdim_conj p G xM Φ hΦx, sdim_piMap p _ (fun _ ↦ hg)]
        simp
      have hsdim_even : sdimNat p m = -(m : ZMod p) := by
        rw [sdimNat, pow_succ, hmev.neg_one_pow]; ring
      rw [hs1, hsdim_even, hsx]; ring
    · intro c hc hcm
      rw [Finset.mem_Icc] at hc
      obtain ⟨e, he⟩ := hbl_DM_S c
      have _ : Subsingleton (BottomLayer S c) := hsub_ne c hc.1 hcm
      have h0 : sdim p (bottomLayerMap DM xM hcomm c) = 0 := by
        rw [OddPBarrier.sdim_conj p _ _ e he]
        simp [sdim, Module.finrank_zero_of_subsingleton]
      rw [h0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

/-- Tail sum `∑_{j=0}^{p-3} ((j+2)!)⁻¹ e^j` in `hookU = 1 + e * hookUTail`. -/
private noncomputable def hookUTail (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j

omit [FiniteDimensional K A] in
private lemma hookU_eq_one_add_mul (p : ℕ) (hp2 : 2 ≤ p) :
    hookU K A p = 1 + derivationExt p (hookE K A) * hookUTail K A p := by
  have hr : p - 1 = (p - 2) + 1 := by omega
  rw [hookU, hr, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
  rw [add_comm]
  congr 1
  simp only [hookUTail, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, ← pow_succ']

omit [FiniteDimensional K A] in
private lemma hookE_pow_p_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] :
    derivationExt p (hookE K A) ^ p = 0 := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  rw [derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 p]
  have hp0 : ((p.factorial : ℕ) : K) = 0 :=
    (CharP.cast_eq_zero_iff K p p.factorial).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  rw [hp0, zero_smul]

omit [FiniteDimensional K A] in
private lemma hookE_mul_extE_eq_zero (p : ℕ) :
    derivationExt p (hookE K A) * extMap p (hookE K A) = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, extMap,
    exteriorPower.map_apply_ιMulti, derivationExt_ιMulti, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : hookE K A ((hookE K A ∘ v) t) = 0 := by
    change (hookE K A ^ 2) (v t) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)

omit [FiniteDimensional K A] in
private lemma extE_mul_hookE_eq_zero (p : ℕ) :
    extMap p (hookE K A) * derivationExt p (hookE K A) = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, derivationExt_ιMulti,
    map_sum, extMap, exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : (hookE K A ∘ Function.update v t (hookE K A (v t))) t = 0 := by
    simp only [Function.comp_apply, Function.update_self]
    change (hookE K A ^ 2) (v t) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero t h0

omit [FiniteDimensional K A] in
private lemma extE_sq_eq_zero (p : ℕ) (hp1 : 1 ≤ p) :
    extMap p (hookE K A) ^ 2 = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, sq, Module.End.mul_apply, extMap,
    exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
  have h0 : (hookE K A ∘ hookE K A ∘ v) ⟨0, hp1⟩ = 0 := by
    change (hookE K A ^ 2) (v ⟨0, hp1⟩) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp1⟩ h0

omit [FiniteDimensional K A] in
private lemma hookDP_pow_of_ge_two (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (hk : 2 ≤ k) :
    (extMap p (1 + hookE K A) - 1) ^ k =
      (derivationExt p (hookE K A) * hookU K A p) ^ k := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  let e := derivationExt p (hookE K A)
  let U := hookU K A p
  let extE := extMap p (hookE K A)
  have hUe : Commute U e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have he_ext : e * extE = 0 := hookE_mul_extE_eq_zero p
  have hext_e : extE * e = 0 := extE_mul_hookE_eq_zero p
  have hext2 : extE ^ 2 = 0 := extE_sq_eq_zero p hp1
  have hbase : (extMap p (1 + hookE K A) - 1) ^ 2 = (e * U) ^ 2 := by
    rw [hookDP_decomp p, sq, sq, add_mul, mul_add, mul_add]
    have h1 : e * U * extE = 0 := by rw [← hUe.eq, mul_assoc, he_ext, mul_zero]
    have h2 : extE * (e * U) = 0 := by rw [← mul_assoc, hext_e, zero_mul]
    have h3 : extE * extE = 0 := by rw [← sq]; exact hext2
    rw [h1, h2, h3, add_zero, add_zero, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => exact hbase
  | succ m ihm =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ', pow_succ', ihm]
    conv_lhs => rw [hookDP_decomp p]
    rw [add_mul]
    have hzero : extE * (e * U) ^ (2 + m) = 0 := by
      rw [show 2 + m = (1 + m) + 1 by omega, pow_succ', ← mul_assoc, ← mul_assoc, hext_e, zero_mul,
        zero_mul]
    rw [hzero, add_zero]

omit [FiniteDimensional K A] in
private lemma hookDP_pow_of_extE_zero (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    {v : ⋀[K]^p (A × A)} (hv : extMap p (hookE K A) v = 0) :
    ((extMap p (1 + hookE K A) - 1) ^ k) v =
      ((derivationExt p (hookE K A) * hookU K A p) ^ k) v := by
  match k with
  | 0 => rfl
  | 1 => rw [pow_one, pow_one, hookDP_decomp p, LinearMap.add_apply, hv, add_zero]
  | k + 2 => rw [hookDP_pow_of_ge_two p (by omega)]

omit [FiniteDimensional K A] in
private lemma hookU_pow_of_e_zero (p : ℕ) (hp2 : 2 ≤ p) (n : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : derivationExt p (hookE K A) v = 0) :
    (hookU K A p ^ n) v = v := by
  have hcomm : Commute (derivationExt p (hookE K A)) (hookUTail K A p) :=
    Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right rfl j).smul_right _
  have h1 : hookU K A p v = v := by
    rw [hookU_eq_one_add_mul p hp2, LinearMap.add_apply, Module.End.one_apply, hcomm.eq,
      Module.End.mul_apply, hv, map_zero, add_zero]
  induction n with
  | zero => rfl
  | succ n ihn => rw [pow_succ', Module.End.mul_apply, ihn, h1]

omit [FiniteDimensional K A] in
private lemma hookDP_pow_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) :
    (extMap p (1 + hookE K A) - 1) ^ (p - 1) = derivationExt p (hookE K A) ^ (p - 1) := by
  let e := derivationExt p (hookE K A)
  let U := hookU K A p
  have hUe : Commute U e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hep : e ^ p = 0 := hookE_pow_p_eq_zero p
  rw [hookDP_pow_of_ge_two p (by omega), hUe.symm.mul_pow (p - 1)]
  have hmul : ∀ n : ℕ, e ^ (p - 1) * U ^ n = e ^ (p - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, ← mul_assoc, ihn, show U = 1 + e * hookUTail K A p from
        hookU_eq_one_add_mul p (by omega), mul_add, mul_one,
        ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hep, zero_mul, add_zero]
  exact hmul (p - 1)

omit [FiniteDimensional K A] in
private lemma hookDP_pow_p_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) :
    (extMap p (1 + hookE K A) - 1) ^ p = 0 := by
  let e := derivationExt p (hookE K A)
  have hUe : Commute (hookU K A p) e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hsplit : (extMap p (1 + hookE K A) - 1) ^ p =
      (extMap p (1 + hookE K A) - 1) * (extMap p (1 + hookE K A) - 1) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hsplit, hookDP_pow_p_sub_one p hp3, hookDP_decomp p,
    add_mul, ← hUe.eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p),
    hookE_pow_p_eq_zero p, mul_zero, zero_add]
  rw [show p - 1 = (p - 2) + 1 by omega, pow_succ', ← mul_assoc, extE_mul_hookE_eq_zero p, zero_mul]

/-- Helper: opaque-type builder of the Jordan chain equivalence `Φ : (Fin m → W) ≃ₗ[K] Tk`
on a non-top Casimir eigenspace (keeps `exteriorPower` out of scope for fast elaboration). -/
private lemma hook_nontop_chain_build {Tk : Type*} [AddCommGroup Tk] [Module K Tk]
    (p k0 : ℕ) [Fact p.Prime] [CharP K p] (hk1 : 2 ≤ k0) (hk2 : k0 ≤ (p - 1) / 2)
    (hp3 : 3 ≤ p) (ek fk xk : Module.End K Tk)
    (π : Fin (p + 1) → Module.End K Tk)
    (hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z)
    (hπ_idem : ∀ (i : Fin (p + 1)) (z : Tk), π i (π i z) = π i z)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ z : Tk, π i (π j z) = 0)
    (hπ_zero_lo : ∀ i : Fin (p + 1), i.1 < k0 → π i = 0)
    (hπ_zero_hi : ∀ i : Fin (p + 1), p - k0 < i.1 → π i = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (z : Tk),
      π i z = z → π ⟨i.1 + 1, by omega⟩ (ek z) = ek z)
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (z : Tk),
      π i z = z → π ⟨i.1 - 1, by omega⟩ (fk z) = fk z)
    (hx_comm_e : Commute xk ek)
    (hx_comm_π : ∀ i : Fin (p + 1), Commute xk (π i))
    (lam : ℕ → K)
    (hlam_ne : ∀ i : ℕ, k0 ≤ i → i < p - k0 → lam i ≠ 0)
    (hfe_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → (4 : K) • fk (ek z) = lam i.1 • z)
    (hef_W : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ (z : Tk),
      π i z = z → (4 : K) • ek (fk z) = lam (i.1 - 1) • z) :
    let m : ℕ := p - 2 * k0 + 1
    let idxK : Fin (p + 1) := ⟨k0, by omega⟩
    let W : Submodule K Tk := LinearMap.range (π idxK)
    have hW_inv : ∀ w ∈ W, xk w ∈ W := by
      rintro _ ⟨v, rfl⟩
      exact ⟨xk v, LinearMap.congr_fun (hx_comm_π idxK).eq.symm v⟩
    ∃ Φ : (Fin m → W) ≃ₗ[K] Tk,
      (∀ c, Φ (LinearMap.piMap (fun _ : Fin m ↦ xk.restrict hW_inv) c) = xk (Φ c)) ∧
      (∀ c, Φ (fun t : Fin m ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) = ek (Φ c)) := by
  intro m idxK W hW_inv
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  let g : Module.End K W := xk.restrict hW_inv
  have hek_pow_mem : ∀ (t : ℕ) (ht : t < m) (w : W),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ ((ek ^ t) w.1) = (ek ^ t) w.1 := fun t ↦ by
    induction t with
    | zero =>
      intro _ w
      rcases w.2 with ⟨v, hv⟩
      rw [pow_zero, Module.End.one_apply, ← hv]
      exact hπ_idem idxK v
    | succ t iht =>
      intro ht w
      rw [pow_succ', Module.End.mul_apply]
      have hprev := iht (by omega) w
      have hmap := he_maps ⟨k0 + t, by dsimp [m] at ht; omega⟩
        (by dsimp only; dsimp [m] at ht; omega) _ hprev
      have hidx : (⟨k0 + t + 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
          ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hmap
  have hek_top_zero : ∀ w : W, (ek ^ m) w.1 = 0 := fun w ↦ by
    have hprev := hek_pow_mem (m - 1) (by omega) w
    have h1 : π ⟨p - k0 + 1, by omega⟩ (ek ((ek ^ (m - 1)) w.1)) = ek ((ek ^ (m - 1)) w.1) := by
      have hmap := he_maps ⟨k0 + (m - 1), by dsimp [m]; omega⟩
        (by dsimp only; dsimp [m]; omega) _ hprev
      have hidx : (⟨k0 + (m - 1) + 1, by dsimp [m]; omega⟩ : Fin (p + 1)) =
          ⟨p - k0 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
      rwa [hidx] at hmap
    have heq : (ek ^ m) w.1 = ek ((ek ^ (m - 1)) w.1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ', Module.End.mul_apply]
    rw [heq, ← h1, hπ_zero_hi ⟨p - k0 + 1, by omega⟩ (by dsimp only; omega), LinearMap.zero_apply]
  let fInv : ℕ → Module.End K Tk :=
    Nat.rec 1 (fun t acc ↦ ((4 : K) * (lam (k0 + t))⁻¹) • (acc * fk))
  have hfInv_zero : fInv 0 = 1 := rfl
  have hfInv_succ : ∀ t, fInv (t + 1) = ((4 : K) * (lam (k0 + t))⁻¹) • (fInv t * fk) := fun _ ↦ rfl
  have hfInv_left : ∀ (t : ℕ) (ht : t < m) (w : W), fInv t ((ek ^ t) w.1) = w.1 := fun t ↦ by
    induction t with
    | zero => intro _ w; rw [hfInv_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ t iht =>
      intro ht w
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        ← map_smul, mul_comm (4 : K), ← smul_smul]
      have hmem := hek_pow_mem t (by omega) w
      rw [hfe_W ⟨k0 + t, by dsimp [m] at ht; omega⟩ _ hmem, smul_smul,
        inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega) (by dsimp [m] at ht; omega)), one_smul]
      exact iht (by omega) w
  have hfInv_mem : ∀ (t : ℕ) (ht : t < m) (z : Tk),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ z = z → fInv t z ∈ W := fun t ↦ by
    induction t with
    | zero => intro _ z hz; exact ⟨z, hz⟩
    | succ t iht =>
      intro ht z hz
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply]
      refine Submodule.smul_mem W _ (iht (by omega) (fk z) ?_)
      have hmap := hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩
        (by dsimp only; omega) z hz
      have hidx : (⟨k0 + (t + 1) - 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
          ⟨k0 + t, by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hmap
  have hfInv_right : ∀ (t : ℕ) (ht : t < m) (z : Tk),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ z = z → (ek ^ t) (fInv t z) = z := fun t ↦ by
    induction t with
    | zero => intro _ z _; rw [hfInv_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ t iht =>
      intro ht z hz
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply, map_smul, pow_succ',
        Module.End.mul_apply]
      have hfz : π ⟨k0 + t, by dsimp [m] at ht; omega⟩ (fk z) = fk z := by
        have hmap := hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩
          (by dsimp only; omega) z hz
        have hidx : (⟨k0 + (t + 1) - 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
            ⟨k0 + t, by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx] at hmap
      rw [iht (by omega) (fk z) hfz, mul_comm (4 : K), ← smul_smul]
      rw [hef_W ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ (by dsimp only; omega) z hz]
      have hsub : k0 + (t + 1) - 1 = k0 + t := by omega
      rw [hsub, smul_smul, inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega)
        (by dsimp [m] at ht; omega)), one_smul]
  let toF : (Fin m → W) →ₗ[K] Tk :=
    { toFun := fun c ↦ ∑ t : Fin m, (ek ^ t.1) (c t).1
      map_add' := fun c₁ c₂ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [map_smul, Finset.smul_sum] }
  let invF : Tk →ₗ[K] (Fin m → W) :=
    { toFun := fun z t ↦
        ⟨fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z),
          hfInv_mem t.1 t.2 _ (hπ_idem _ z)⟩
      map_add' := fun z₁ z₂ ↦ funext fun t ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r z ↦ funext fun t ↦ Subtype.ext (by simp [map_smul]) }
  let Φ : (Fin m → W) ≃ₗ[K] Tk := LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hterm : ∀ t : Fin m,
          (ek ^ t.1) (fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z)) =
            π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z := fun t ↦
        hfInv_right t.1 t.2 _ (hπ_idem _ z)
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
      conv_rhs => rw [← hπ_sum z]
      refine Finset.sum_bij_ne_zero (fun t _ _ ↦ ⟨k0 + t.1, by dsimp [m] at t; omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun t₁ _ _ t₂ _ _ heq ↦ Fin.ext (by
          have := congrArg Fin.val heq; dsimp only at this; omega))
        (fun i _ hi_ne ↦ by
          have hi1 : k0 ≤ i.1 := by
            by_contra hlt; push Not at hlt
            exact hi_ne (by rw [hπ_zero_lo i hlt]; rfl)
          have hi2 : i.1 ≤ p - k0 := by
            by_contra hgt; push Not at hgt
            exact hi_ne (by rw [hπ_zero_hi i hgt]; rfl)
          refine ⟨⟨i.1 - k0, by dsimp [m]; omega⟩, Finset.mem_univ _, ?_,
            Fin.ext (by dsimp only; omega)⟩
          have hidx : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (p + 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx])
        (fun _ _ _ ↦ rfl))
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| by
      change fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ (∑ s : Fin m, (ek ^ s.1) (c s).1)) =
        (c t).1
      rw [map_sum, map_sum, Finset.sum_eq_single t]
      · rw [hek_pow_mem t.1 t.2 (c t), hfInv_left t.1 t.2 (c t)]
      · intro s _ hst
        have hne : (⟨k0 + t.1, by dsimp [m] at t; omega⟩ : Fin (p + 1)) ≠
            ⟨k0 + s.1, by dsimp [m] at s; omega⟩ := fun h ↦
          hst (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)).symm
        have h0 : π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ ((ek ^ s.1) (c s).1) = 0 := by
          rw [← hek_pow_mem s.1 s.2 (c s)]
          exact hπ_orth _ _ hne _
        rw [h0, map_zero]
      · intro hm; exact (hm (Finset.mem_univ t)).elim)
  refine ⟨Φ, fun c ↦ ?_, fun c ↦ ?_⟩
  · change ∑ t : Fin m, (ek ^ t.1) (g (c t)).1 = xk (∑ t : Fin m, (ek ^ t.1) (c t).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact LinearMap.congr_fun (hx_comm_e.pow_right t.1).eq.symm (c t).1
  · change ∑ t : Fin m, (ek ^ t.1) (if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0 : W).1 =
      ek (∑ s : Fin m, (ek ^ s.1) (c s).1)
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    simp only [lt_irrefl, ↓reduceDIte, ZeroMemClass.coe_zero, map_zero, zero_add]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
    have hlast : ek ((ek ^ (m - 1)) (c ⟨m - 1, by omega⟩).1) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hek_top_zero _
    rw [hlast, zero_add]
    refine Finset.sum_bij (fun t _ ↦ (⟨t.1 - 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦
        (Finset.ne_of_mem_erase ht) (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : 0 < t₁.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht₁) (Fin.ext h)
      have h2 : 0 < t₂.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht₂) (Fin.ext h)
      have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
    · intro s hs
      have hlt : s.1 + 1 < m := by
        have hne : s.1 ≠ m - 1 := fun h ↦ (Finset.ne_of_mem_erase hs) (Fin.ext h)
        omega
      exact ⟨⟨s.1 + 1, hlt⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro t ht
      have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht) (Fin.ext h)
      simp only [ht0, ↓reduceDIte]
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel ht0]

/-- Helper: opaque-type wrapper combining `hook_nontop_chain_build` and `hook_chain_sdimSP`
so `hook_nontop_summand` never elaborates `Fin m → W` or `sdimSP` over `exteriorPower`. -/
private lemma hook_nontop_abstract {Tk : Type*} [AddCommGroup Tk] [Module K Tk]
    [FiniteDimensional K Tk] (p k0 : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hk1 : 2 ≤ k0) (hk2 : k0 ≤ (p - 1) / 2) (hp3 : 3 ≤ p)
    (ek fk xk Dk : Module.End K Tk) (hxk_unip : IsUnipotent xk) (hcomm : Commute Dk xk)
    (π : Fin (p + 1) → Module.End K Tk)
    (hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z)
    (hπ_idem : ∀ (i : Fin (p + 1)) (z : Tk), π i (π i z) = π i z)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ z : Tk, π i (π j z) = 0)
    (hπ_zero_lo : ∀ i : Fin (p + 1), i.1 < k0 → π i = 0)
    (hπ_zero_hi : ∀ i : Fin (p + 1), p - k0 < i.1 → π i = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (z : Tk),
      π i z = z → π ⟨i.1 + 1, by omega⟩ (ek z) = ek z)
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (z : Tk),
      π i z = z → π ⟨i.1 - 1, by omega⟩ (fk z) = fk z)
    (hx_comm_e : Commute xk ek)
    (hx_comm_π : ∀ i : Fin (p + 1), Commute xk (π i))
    (Qk : Module.End K Tk) (hQk_comm : Commute Qk ek) (hDk_eq : Dk = ek * (1 + ek * Qk))
    (lam : ℕ → K) (hlam_ne : ∀ i : ℕ, k0 ≤ i → i < p - k0 → lam i ≠ 0)
    (hfe_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → (4 : K) • fk (ek z) = lam i.1 • z)
    (hef_W : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ (z : Tk),
      π i z = z → (4 : K) • ek (fk z) = lam (i.1 - 1) • z) :
    (∀ c : ℕ, blockCount (bottomLayerMap Dk xk hcomm (p - 1)) c = 0) ∧
    sdimSP p Dk xk hcomm = -sdim p xk := by
  obtain ⟨Φ, hΦx, hΦe⟩ := hook_nontop_chain_build p k0 hk1 hk2 hp3 ek fk xk π
    hπ_sum hπ_idem hπ_orth hπ_zero_lo hπ_zero_hi he_maps hf_maps hx_comm_e hx_comm_π
    lam hlam_ne hfe_W hef_W
  let m : ℕ := p - 2 * k0 + 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmp : m < p - 1 := by dsimp [m]; omega
  have hmev : Even m := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 1 - k0, by dsimp [m]; omega⟩
  have hg_unip : IsUnipotent (xk.restrict (by
      rintro _ ⟨v, rfl⟩
      exact ⟨xk v, LinearMap.congr_fun (hx_comm_π ⟨k0, by omega⟩).eq.symm v⟩ :
      ∀ w ∈ LinearMap.range (π ⟨k0, by omega⟩), xk w ∈ LinearMap.range (π ⟨k0, by omega⟩))) :=
    isUnipotent_restrict hxk_unip _
  exact hook_chain_sdimSP p m hm2 hmp hmev hg_unip hcomm hQk_comm hDk_eq Φ hΦx hΦe

/-- Helper: concrete setup on a non-top Casimir eigenspace `Tk = ker(C - c(k))`. -/
private lemma hook_nontop_proj_and_D (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)})
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (he_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      derivationExt p (hookE K A) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hπ_inv : ∀ (i : Fin (p + 1)), ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      hookProj K A p i v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k)))) :
    let Tk := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k)))
    let ek : Module.End K Tk := (derivationExt p (hookE K A)).restrict he_inv
    let π (i : Fin (p + 1)) : Module.End K Tk := (hookProj K A p i).restrict (hπ_inv i)
    let Dk : Module.End K Tk := (extMap p (1 + hookE K A) - 1).restrict hD_inv
    let Qk : Module.End K Tk :=
      ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • ek ^ j
    (∀ i : Fin (p + 1), i.1 < k.1 → π i = 0) ∧
    (∀ i : Fin (p + 1), p - k.1 < i.1 → π i = 0) ∧
    Commute Qk ek ∧
    Dk = ek * (1 + ek * Qk) := by
  intro Tk ek π Dk Qk
  have hk_bounds := Finset.mem_Icc.mp k.2
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hCv : ∀ v : Tk, hookCasimir K A p v.1 = hookCasEig K k.1 • v.1 := fun v ↦ by
    have h0 : (hookCasimir K A p - hookCasEig K k.1 • 1) v.1 = 0 := by
      have hv := LinearMap.mem_ker.mp v.2
      simpa [hookCasPoly, Algebra.algebraMap_eq_smul_one] using hv
    exact sub_eq_zero.mp h0
  have hQ_eval_ne : ∀ r : ℕ, r < k.1 → (hookQ K r).eval (hookCasEig K k.1) ≠ 0 := fun r hr ↦ by
    simp only [hookQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    refine mul_ne_zero (pow_ne_zero 2 (hookCasEig_ne_zero p hp_odd k.2)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro l hl; rw [Finset.mem_Icc] at hl
    exact sub_ne_zero.mpr fun heq ↦ by
      have := hookCasEig_injective p hp_odd k.2 (Finset.mem_Icc.mpr ⟨hl.1, by omega⟩) heq
      omega
  have haeval_eig : ∀ (q : Polynomial K) (v : Tk),
      Polynomial.aeval (hookCasimir K A p) q v.1 = (q.eval (hookCasEig K k.1)) • v.1 := fun q v ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
      have hpow : ∀ t : ℕ, (hookCasimir K A p ^ t) v.1 = (hookCasEig K k.1 ^ t) • v.1 := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', Module.End.mul_apply, iht, map_smul, hCv v, smul_smul, pow_succ]
      rw [hpow n, smul_smul]
  have hπ_zero_lo : ∀ (i : Fin (p + 1)), i.1 < k.1 → π i = 0 := fun i hi ↦ by
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hmem : (π i v).1 ∈ hookW K A p i := hookProj_mem_W p i v.1
    have hidx : (⟨i.1, by omega⟩ : Fin (p + 1)) = i := Fin.ext rfl
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd i.1 (by omega)).1 _
      (hidx.symm ▸ hmem)
    rw [haeval_eig] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hQ_eval_ne i.1 hi)
  have hπ_zero_hi : ∀ (i : Fin (p + 1)), p - k.1 < i.1 → π i = 0 := fun i hi ↦ by
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hmem : (π i v).1 ∈ hookW K A p i := hookProj_mem_W p i v.1
    have hidx : (⟨p - (p - i.1), by omega⟩ : Fin (p + 1)) = i :=
      Fin.ext (by dsimp only; have := i.2; omega)
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - i.1) (by omega)).2 _
      (hidx.symm ▸ hmem)
    rw [hidx, haeval_eig] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hQ_eval_ne (p - i.1) (by omega))
  have hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z := fun z ↦ Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) z.1
    simpa [LinearMap.coe_sum, Finset.sum_apply, π] using this
  have hextE_zero : ∀ v : Tk, extMap p (hookE K A) v.1 = 0 := fun v ↦ by
    have hv : v.1 = ∑ i : Fin (p + 1), (π i v).1 := by
      rw [← AddSubmonoidClass.coe_finsetSum, hπ_sum v]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · rw [hπ_zero_lo i (by omega), LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero]
    · exact hookExtE_on_W_pos p i (Nat.pos_of_ne_zero hi0) (hookProj_mem_W p i v.1)
  have hQk_comm : Commute Qk ek := Commute.sum_left _ _ _ fun j _ ↦
    (Commute.pow_left rfl j).smul_left _
  have hDk_eq : Dk = ek * (1 + ek * Qk) := by
    have hpow_val : ∀ (j : ℕ) (w : Tk), ((ek ^ j) w).1 =
        ((derivationExt p (hookE K A)) ^ j) w.1 := fun j ↦ by
      induction j with
      | zero => intro w; rfl
      | succ j ihj =>
        intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg (derivationExt p (hookE K A)) (ihj w)
    apply LinearMap.ext; intro v; apply Subtype.ext
    change (extMap p (1 + hookE K A) - 1) v.1 = derivationExt p (hookE K A) ((1 + ek * Qk) v).1
    have hQ_val : (Qk v).1 = hookUTail K A p v.1 := by
      simp only [Qk, hookUTail, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpow_val j v)
    have h1Q : ((1 + ek * Qk) v).1 = hookU K A p v.1 := by
      rw [hookU_eq_one_add_mul p (by omega)]
      change v.1 + derivationExt p (hookE K A) (Qk v).1 =
        v.1 + derivationExt p (hookE K A) (hookUTail K A p v.1)
      rw [hQ_val]
    rw [hookDP_decomp p, LinearMap.add_apply, Module.End.mul_apply, hextE_zero v, add_zero, h1Q]
  exact ⟨hπ_zero_lo, hπ_zero_hi, hQk_comm, hDk_eq⟩

/-- Helper (Phase 3B): each non-top Casimir eigenspace `ker(C - c(k))` (`2 ≤ k ≤ (p - 1) / 2`)
has vanishing `(p - 1)`-th layer and satisfies `sdimSP = -sdim`. -/
private lemma hook_nontop_summand (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) (k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)})
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      extMap p (LinearMap.prodMap x x) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv)) :
    (∀ c : ℕ, blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
        ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c = 0) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm =
      -sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) := by
  have hk_bounds := Finset.mem_Icc.mp k.2
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  let Tk := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k)))
  have hCv : ∀ v : Tk, hookCasimir K A p v.1 = hookCasEig K k.1 • v.1 := fun v ↦ by
    have h0 : (hookCasimir K A p - hookCasEig K k.1 • 1) v.1 = 0 := by
      have hv := LinearMap.mem_ker.mp v.2
      simpa [hookCasPoly, Algebra.algebraMap_eq_smul_one] using hv
    exact sub_eq_zero.mp h0
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have he_inv : ∀ v ∈ Tk, derivationExt p (hookE K A) v ∈ Tk := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hCe.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  have hf_inv : ∀ v ∈ Tk, derivationExt p (hookF K A) v ∈ Tk := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hCf.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  have hπ_inv : ∀ i : Fin (p + 1), ∀ v ∈ Tk, hookProj K A p i v ∈ Tk := fun i v hv ↦ by
    have hc := hookProj_commute_of_preserves_W (K := K) (A := A) p
      (hookCasimir_preserves_W (K := K) (A := A) p) i
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  let ek : Module.End K Tk := (derivationExt p (hookE K A)).restrict he_inv
  let fk : Module.End K Tk := (derivationExt p (hookF K A)).restrict hf_inv
  let π (i : Fin (p + 1)) : Module.End K Tk := (hookProj K A p i).restrict (hπ_inv i)
  let xk : Module.End K Tk := (extMap p (LinearMap.prodMap x x)).restrict hx_inv
  obtain ⟨hπ_zero_lo, hπ_zero_hi, hQk_comm, hDk_eq⟩ :=
    hook_nontop_proj_and_D p hp_odd k hD_inv he_inv hπ_inv
  have hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z := fun z ↦ Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) z.1
    simpa [LinearMap.coe_sum, Finset.sum_apply, π] using this
  have hπ_mem_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → z.1 ∈ hookW K A p i := fun i z hz ↦ by
    rw [← hz]; exact hookProj_mem_W p i z.1
  have hxk_comm_e : Commute xk ek := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
    exact LinearMap.congr_fun (commute_derivationExt_extMap p hxE).symm.eq v.1
  have hxk_comm_π : ∀ i : Fin (p + 1), Commute xk (π i) := fun i ↦ by
    have hx_pres : ∀ j : Fin (p + 1), ∀ v ∈ hookW K A p j,
        extMap p (LinearMap.prodMap x x) v ∈ hookW K A p j := by
      rintro j _ ⟨z, rfl⟩
      exact ⟨TensorProduct.map (extMap j.1 x) (extMap (p - j.1) x) z,
        (LinearMap.congr_fun (extProdSummand_naturality x x p j) z).symm⟩
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    exact LinearMap.congr_fun (hookProj_commute_of_preserves_W p hx_pres i).eq v.1
  let lam (i : ℕ) : K := hookCasEig K k.1 - ((4 * i * (i + 1) : ℕ) : K)
  have hlam_ne : ∀ i : ℕ, k.1 ≤ i → i < p - k.1 → lam i ≠ 0 := fun i hi1 hi2 ↦ by
    have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    have h4ne : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
    have hfac : lam i = -((4 : K) * (((i + 1 - k.1 : ℕ) : K) * ((k.1 + i : ℕ) : K))) := by
      simp only [lam, hookCasEig, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ k.1), Nat.cast_sub (by omega : k.1 ≤ i + 1),
        Nat.cast_add, Nat.cast_one]; ring
    rw [hfac]
    have hne1 : ((i + 1 - k.1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p (i + 1 - k.1)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hne2 : ((k.1 + i : ℕ) : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p (k.1 + i)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact neg_ne_zero.mpr (mul_ne_zero h4ne (mul_ne_zero hne1 hne2))
  exact hook_nontop_abstract p k.1 hp_odd hk_bounds.1 hk_bounds.2 hp3 ek fk xk
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
    (isUnipotent_restrict (isUnipotent_extMap p (isUnipotent_prodMap hx hx) p) hx_inv)
    hcomm π hπ_sum
    (fun i z ↦ Subtype.ext (hookProj_eq_self_of_mem_W p i (hookProj_mem_W p i z.1)))
    (fun i j hij z ↦ Subtype.ext (hookProj_eq_zero_of_mem_W_ne p hij (hookProj_mem_W p j z.1)))
    hπ_zero_lo hπ_zero_hi
    (fun i hi z hz ↦ Subtype.ext (hookProj_eq_self_of_mem_W p _
      (hookE_maps_W p i hi (hπ_mem_W i z hz))))
    (fun i hi z hz ↦ Subtype.ext (hookProj_eq_self_of_mem_W p _
      (hookF_maps_W p i hi (hπ_mem_W i z hz))))
    hxk_comm_e hxk_comm_π _ hQk_comm hDk_eq lam hlam_ne
    (fun i z hz ↦ Subtype.ext <| by
      change (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) z.1) = lam i.1 • z.1
      rw [hook_four_fe_on_W p i (hπ_mem_W i z hz), hCv z, ← sub_smul])
    (fun i hi z hz ↦ Subtype.ext <| by
      change (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) z.1) =
        lam (i.1 - 1) • z.1
      rw [hook_four_ef_on_W p i hi (hπ_mem_W i z hz), hCv z, ← sub_smul]
      congr 1; simp only [lam, Nat.sub_add_cancel hi])

/-- Canonical embedding `Λ^p A ↪ Λ^p(A × A)` onto weight space `W_0` via `inr`. -/
private noncomputable def hookEmbed0 (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inr K A A)

/-- Canonical embedding `Λ^p A ↪ Λ^p(A × A)` onto weight space `W_p` via `inl`. -/
private noncomputable def hookEmbedP (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inl K A A)

/-- Canonical linear equivalence `A ≃ₗ[K] Λ^(p - (p - 1)) A` when `1 ≤ p`. -/
private noncomputable def hookιOneEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (hp1 : 1 ≤ p) : A ≃ₗ[K] (⋀[K]^(p - (p - 1)) A) :=
  let idx0 : Fin (p - (p - 1)) := ⟨0, by omega⟩
  have hfin_eq : ∀ t : Fin (p - (p - 1)), t = idx0 := fun t ↦ Fin.ext (by dsimp [idx0]; omega)
  let toF : A →ₗ[K] (⋀[K]^(p - (p - 1)) A) :=
    { toFun := fun a ↦ exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a)
      map_add' := fun a₁ a₂ ↦ by
        have h1 : (fun _ : Fin (p - (p - 1)) ↦ a₁ + a₂) =
            Function.update (fun _ ↦ a₁) idx0 (a₁ + a₂) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h2 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a₁) idx0 a₁ = (fun _ ↦ a₁) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h3 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a₁) idx0 a₂ = (fun _ ↦ a₂) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        rw [h1, (exteriorPower.ιMulti K (p - (p - 1))).map_update_add, h2, h3]
      map_smul' := fun c a ↦ by
        have h1 : (fun _ : Fin (p - (p - 1)) ↦ c • a) =
            Function.update (fun _ ↦ a) idx0 (c • a) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h2 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a) idx0 a = (fun _ ↦ a) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        rw [h1, (exteriorPower.ιMulti K (p - (p - 1))).map_update_smul, h2]; rfl }
  let invAlt : AlternatingMap K A A (Fin (p - (p - 1))) :=
    { toFun := fun v ↦ v idx0
      map_update_add' := fun v i x y ↦ by
        rw [hfin_eq i, Function.update_self, Function.update_self, Function.update_self]
      map_update_smul' := fun v i c x ↦ by
        rw [hfin_eq i, Function.update_self, Function.update_self]
      map_eq_zero_of_eq' := fun v i j _ hij ↦ (hij (by rw [hfin_eq i, hfin_eq j])).elim }
  let invF : (⋀[K]^(p - (p - 1)) A) →ₗ[K] A := exteriorPower.alternatingMapLinearEquiv invAlt
  LinearEquiv.ofLinearMap toF invF
    (by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      have hinv : invF (exteriorPower.ιMulti K (p - (p - 1)) v) = v idx0 := by
        simp [invF, invAlt]
      change exteriorPower.ιMulti K (p - (p - 1))
          (fun _ ↦ invF (exteriorPower.ιMulti K (p - (p - 1)) v)) =
        exteriorPower.ιMulti K (p - (p - 1)) v
      rw [hinv]
      congr 1; funext t; rw [hfin_eq t])
    (LinearMap.ext fun a ↦ by
      simp [toF, invF, invAlt])

/-- Canonical embedding `Λ^(p - 1) A ⊗ A ↪ Λ^p(A × A)` onto weight space `W_{p - 1}`. -/
private noncomputable def hookEmbedP1 (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (hp1 : 1 ≤ p) : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p (A × A)) :=
  (extProdSummand K A A p ⟨p - 1, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).toLinearMap

omit [FiniteDimensional K A] in
private lemma hookEmbed0_injective (p : ℕ) : Function.Injective (hookEmbed0 K A p) := by
  refine Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.snd K A A)) fun ω ↦ ?_
  change (exteriorPower.map p (LinearMap.snd K A A) ∘ₗ exteriorPower.map p (LinearMap.inr K A A))
    ω = ω
  rw [← exteriorPower.map_comp]
  have hcomp : (LinearMap.snd K A A).comp (LinearMap.inr K A A) = LinearMap.id := rfl
  rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]

omit [FiniteDimensional K A] in
private lemma hookEmbedP_injective (p : ℕ) : Function.Injective (hookEmbedP K A p) := by
  refine Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.fst K A A)) fun ω ↦ ?_
  change (exteriorPower.map p (LinearMap.fst K A A) ∘ₗ exteriorPower.map p (LinearMap.inl K A A))
    ω = ω
  rw [← exteriorPower.map_comp]
  have hcomp : (LinearMap.fst K A A).comp (LinearMap.inl K A A) = LinearMap.id := rfl
  rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]

omit [FiniteDimensional K A] in
private lemma hookEmbed0_range (p : ℕ) :
    LinearMap.range (hookEmbed0 K A p) = hookW K A p ⟨0, Nat.zero_lt_succ p⟩ := by
  have heq_ι : ∀ (u : Fin 0 → A) (w : Fin (p - 0) → A),
      extProdSummand K A A p ⟨0, Nat.zero_lt_succ p⟩
        (exteriorPower.ιMulti K 0 u ⊗ₜ[K] exteriorPower.ιMulti K (p - 0) w) =
      hookEmbed0 K A p (exteriorPower.ιMulti K p w) := fun u w ↦ by
    have h0 : 0 + (p - 0) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti h0, hookEmbed0,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext t
    have hcast : Fin.cast h0.symm t = Fin.natAdd 0 t := Fin.ext (by simp)
    simp only [Function.comp_apply, hcast, Fin.append_right]
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨w, rfl⟩
      rw [← heq_ι Fin.elim0 w]
      exact ⟨_, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro v hv
    exact hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ LinearMap.id
      (LinearMap.range (hookEmbed0 K A p))
      (fun u w ↦ ⟨exteriorPower.ιMulti K p w, (heq_ι u w).symm⟩) v hv

omit [FiniteDimensional K A] in
private lemma hookEmbedP_range (p : ℕ) :
    LinearMap.range (hookEmbedP K A p) = hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
  have heq_ι : ∀ (u : Fin p → A) (w : Fin (p - p) → A),
      extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩
        (exteriorPower.ιMulti K p u ⊗ₜ[K] exteriorPower.ιMulti K (p - p) w) =
      hookEmbedP K A p (exteriorPower.ιMulti K p u) := fun u w ↦ by
    have h0 : p + (p - p) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti h0, hookEmbedP,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext t
    have hcast : Fin.cast h0.symm t = Fin.castAdd (p - p) t := Fin.ext rfl
    simp only [Function.comp_apply, hcast, Fin.append_left]
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨u, rfl⟩
      rw [← heq_ι u (fun j ↦ (Fin.elim0 (j.cast (Nat.sub_self p))))]
      exact ⟨_, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro v hv
    exact hookW_map_le_of_ιMulti p ⟨p, Nat.lt_succ_self p⟩ LinearMap.id
      (LinearMap.range (hookEmbedP K A p))
      (fun u w ↦ ⟨exteriorPower.ιMulti K p u, (heq_ι u w).symm⟩) v hv

private lemma extProdSummand_injective (p : ℕ) (i : Fin (p + 1)) :
    Function.Injective (extProdSummand K A A p i) := by
  classical
  intro z₁ z₂ h
  let s₁ : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z₁
  let s₂ : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z₂
  have hsingle : ∀ z, extProdEquiv K A A p
      (Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z) =
      extProdSummand K A A p i z := fun z ↦ by
    simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have heq : extProdEquiv K A A p s₁ = extProdEquiv K A A p s₂ := by
    rw [hsingle z₁, hsingle z₂, h]
  have hs := congrFun ((extProdEquiv K A A p).injective heq) i
  simpa [s₁, s₂] using hs

private lemma hookEmbedP1_injective (p : ℕ) (hp1 : 1 ≤ p) :
    Function.Injective (hookEmbedP1 K A p hp1) :=
  (extProdSummand_injective p ⟨p - 1, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).injective

omit [FiniteDimensional K A] in
private lemma hookEmbedP1_range (p : ℕ) (hp1 : 1 ≤ p) :
    LinearMap.range (hookEmbedP1 K A p hp1) = hookW K A p ⟨p - 1, by omega⟩ := by
  rw [hookEmbedP1, hookW, LinearMap.range_comp]
  have htop : LinearMap.range (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (TensorProduct.congr _ _).surjective
  rw [htop, Submodule.map_top]

omit [FiniteDimensional K A] in
private lemma hookEmbed0_equivariant (p : ℕ) (x : Module.End K A) (ω : ⋀[K]^p A) :
    extMap p (LinearMap.prodMap x x) (hookEmbed0 K A p ω) =
      hookEmbed0 K A p (extMap p x ω) := by
  change (exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ
      exteriorPower.map p (LinearMap.inr K A A)) ω =
    (exteriorPower.map p (LinearMap.inr K A A) ∘ₗ exteriorPower.map p x) ω
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  have hcomp : (LinearMap.prodMap x x).comp (LinearMap.inr K A A) =
      (LinearMap.inr K A A).comp x := by apply LinearMap.ext; intro a; simp
  rw [hcomp]

omit [FiniteDimensional K A] in
private lemma hookEmbedP_equivariant (p : ℕ) (x : Module.End K A) (ω : ⋀[K]^p A) :
    extMap p (LinearMap.prodMap x x) (hookEmbedP K A p ω) =
      hookEmbedP K A p (extMap p x ω) := by
  change (exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ
      exteriorPower.map p (LinearMap.inl K A A)) ω =
    (exteriorPower.map p (LinearMap.inl K A A) ∘ₗ exteriorPower.map p x) ω
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  have hcomp : (LinearMap.prodMap x x).comp (LinearMap.inl K A A) =
      (LinearMap.inl K A A).comp x := by apply LinearMap.ext; intro a; simp
  rw [hcomp]

omit [FiniteDimensional K A] in
private lemma hookEmbedP1_equivariant (p : ℕ) (hp1 : 1 ≤ p) (x : Module.End K A)
    (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    extMap p (LinearMap.prodMap x x) (hookEmbedP1 K A p hp1 z) =
      hookEmbedP1 K A p hp1 (TensorProduct.map (extMap (p - 1) x) x z) := by
  have h1 := LinearMap.congr_fun (extProdSummand_naturality x x p ⟨p - 1, by omega⟩)
    (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1) z)
  change extMap p (LinearMap.prodMap x x) (hookEmbedP1 K A p hp1 z) = _
  rw [hookEmbedP1, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show extMap p (LinearMap.prodMap x x) (extProdSummand K A A p ⟨p - 1, by omega⟩ _) =
      extProdSummand K A A p ⟨p - 1, by omega⟩
        (TensorProduct.map (extMap (p - 1) x) (extMap (p - (p - 1)) x)
          (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1) z)) from h1]
  have heq : (TensorProduct.map (extMap (p - 1) x) (extMap (p - (p - 1)) x)).comp
        (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1)).toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1)).toLinearMap.comp
        (TensorProduct.map (extMap (p - 1) x) x) := by
    apply TensorProduct.ext'; intro η a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.map_tmul]
    congr 1
    change exteriorPower.map (p - (p - 1)) x
      (exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a)) =
      exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ x a)
    rw [exteriorPower.map_apply_ιMulti]; rfl
  exact congrArg (extProdSummand K A A p ⟨p - 1, by omega⟩) (LinearMap.congr_fun heq z)

omit [FiniteDimensional K A] in
private lemma hookE_embedP1 (p : ℕ) (hp1 : 1 ≤ p) (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 z) =
      hookEmbedP K A p (hookMul p hp1 z) := by
  have heq : (derivationExt p (hookE K A)).comp (hookEmbedP1 K A p hp1) =
      (hookEmbedP K A p).comp (hookMul p hp1) := by
    apply TensorProduct.ext'; intro η a
    let L₁ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      { toFun := fun ξ ↦ derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 (ξ ⊗ₜ[K] a))
        map_add' := fun ξ₁ ξ₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c ξ ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    let L₂ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      { toFun := fun ξ ↦ hookEmbedP K A p (hookMul p hp1 (ξ ⊗ₜ[K] a))
        map_add' := fun ξ₁ ξ₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c ξ ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      change derivationExt p (hookE K A)
          (extProdSummand K A A p ⟨p - 1, by omega⟩
            (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K]
              exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a))) =
        hookEmbedP K A p (hookMul p hp1 (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a))
      have hsum : (p - 1) + (p - (p - 1)) = p := by omega
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti,
        hookMul_tmul_ιMulti, exteriorPower_ofEq_ιMulti (Nat.sub_add_cancel hp1), hookEmbedP,
        exteriorPower.map_apply_ιMulti]
      let f := Fin.append (LinearMap.inl K A A ∘ u)
        (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ a) ∘ Fin.cast hsum.symm
      rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p)]
      · congr 1; funext t
        by_cases ht : t = ⟨p - 1, by omega⟩
        · subst ht
          have h1 : Fin.cast hsum.symm (⟨p - 1, by omega⟩ : Fin p) =
              Fin.natAdd (p - 1) ⟨0, by omega⟩ := Fin.ext (by simp)
          have h2 : Fin.cast (Nat.sub_add_cancel hp1).symm (⟨p - 1, by omega⟩ : Fin p) =
              Fin.natAdd (p - 1) (0 : Fin 1) := Fin.ext (by simp)
          simp only [Function.update_self, Function.comp_apply, h1, h2, Fin.append_right,
            hookE, LinearMap.snd_apply, LinearMap.inr_apply, LinearMap.comp_apply]
        · have ht_lt : t.1 < p - 1 := by
            have hne : t.1 ≠ p - 1 := fun h ↦ ht (Fin.ext h)
            have := t.2; omega
          have h1 : Fin.cast hsum.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht_lt⟩ := Fin.ext rfl
          have h2 : Fin.cast (Nat.sub_add_cancel hp1).symm t =
              Fin.castAdd 1 ⟨t.1, ht_lt⟩ := Fin.ext rfl
          simp only [Function.update_of_ne ht, Function.comp_apply, h1, h2, Fin.append_left]
      · intro t _ hne
        have ht_lt : t.1 < p - 1 := by
          have hne' : t.1 ≠ p - 1 := fun h ↦ hne (Fin.ext h)
          have := t.2; omega
        have h1 : Fin.cast hsum.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht_lt⟩ := Fin.ext rfl
        have h0 : hookE K A (f t) = 0 := by
          simp only [f, Function.comp_apply, h1, Fin.append_left, hookE, LinearMap.comp_apply,
            LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
        exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact LinearMap.congr_fun hL η
  exact LinearMap.congr_fun heq z

omit [FiniteDimensional K A] in
private lemma hookF_embedP (p : ℕ) (hp_odd : Odd p) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    derivationExt p (hookF K A) (hookEmbedP K A p ω) =
      hookEmbedP1 K A p hp1 (hookComul p hp1 ω) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp1))
  have heq : ((derivationExt p (hookF K A)).comp (hookEmbedP K A p)).comp eEq.toLinearMap =
      ((hookEmbedP1 K A p hp1).comp (hookComul p hp1)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change derivationExt p (hookF K A)
        (hookEmbedP K A p (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookEmbedP1 K A p hp1 (hookComul p hp1 (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    have hsum1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
    have hsum2 : (p - 1) + (p - (p - 1)) = p := by omega
    rw [hookComul_ofEq_ιMulti, map_sum, exteriorPower_ofEq_ιMulti hsum1, hookEmbedP,
      exteriorPower.map_apply_ιMulti, derivationExt_ιMulti]
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hsum1.symm k)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin ((p - 1) + 1) → ℕ) h))
      (fun k _ ↦ ⟨Fin.cast hsum1 k, Finset.mem_univ _, by simp⟩)
      (fun k _ ↦ ?_)
    let k' : Fin ((p - 1) + 1) := Fin.cast hsum1.symm k
    have hk_val : k'.1 = k.1 := rfl
    rw [map_smul]
    change exteriorPower.ιMulti K p
        (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
          (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) =
      ((-1 : K) ^ k'.1) • extProdSummand K A A p ⟨p - 1, by omega⟩
        (exteriorPower.ιMulti K (p - 1) (w ∘ k'.succAbove) ⊗ₜ[K]
          exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ w k'))
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum2]
    have hkm : k.1 + (p - 1 - k.1) < p := by omega
    let σ : Equiv.Perm (Fin p) := finShiftCycle k.1 (p - 1 - k.1) hkm
    have hcomp : (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
          (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) ∘ σ =
        Fin.append (LinearMap.inl K A A ∘ w ∘ k'.succAbove)
          (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ w k') ∘ Fin.cast hsum2.symm := by
      funext t
      have hkeq : k.1 + (p - 1 - k.1) = p - 1 := by omega
      have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm t
      rw [hkeq] at hσ
      by_cases ht : t.1 < p - 1
      · have hcast2 : Fin.cast hsum2.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht⟩ := Fin.ext rfl
        by_cases h1 : t.1 < k.1
        · have hst : (σ t).1 = t.1 := by simpa [h1] using hσ
          have hne : σ t ≠ k := fun h ↦ by
            have := congrArg Fin.val h; omega
          have htk : (⟨t.1, ht⟩ : Fin (p - 1)).castSucc < k' := h1
          simp only [Function.comp_apply, Function.update_of_ne hne, hcast2, Fin.append_left,
            Fin.succAbove_of_castSucc_lt _ _ htk]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
        · have hst : (σ t).1 = t.1 + 1 := by simpa [h1, ht] using hσ
          have hne : σ t ≠ k := fun h ↦ by
            have := congrArg Fin.val h; omega
          have htk : k' ≤ (⟨t.1, ht⟩ : Fin (p - 1)).castSucc := Nat.le_of_not_lt h1
          simp only [Function.comp_apply, Function.update_of_ne hne, hcast2, Fin.append_left,
            Fin.succAbove_of_le_castSucc _ _ htk]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
      · have ht_eq : t.1 = p - 1 := by have := t.2; omega
        have hcast2 : Fin.cast hsum2.symm t = Fin.natAdd (p - 1) ⟨0, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hnot1 : ¬ p - 1 < k.1 := by omega
        have hst : σ t = k := Fin.ext (by simpa [ht_eq, hnot1] using hσ)
        simp only [Function.comp_apply, hst, Function.update_self, hcast2, Fin.append_right,
          hookF, LinearMap.inl_apply]
        rfl
    have hperm := (exteriorPower.ιMulti K p).map_perm
      (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
        (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) σ
    rw [hcomp] at hperm
    have hsign_eq : ((-1 : K) ^ (p - 1 - k.1)) = (-1 : K) ^ k'.1 := by
      have hev : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
      have hmul : (-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1 = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : k.1 ≤ p - 1), hev.neg_one_pow]
      have hsq : (-1 : K) ^ k.1 * (-1 : K) ^ k.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : K) ^ (p - 1 - k.1)
          = (-1 : K) ^ (p - 1 - k.1) * ((-1 : K) ^ k.1 * (-1 : K) ^ k.1) := by rw [hsq, mul_one]
        _ = ((-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1) * (-1 : K) ^ k.1 := by ring
        _ = (-1 : K) ^ k'.1 := by rw [hmul, one_mul, hk_val]
    have hinv : exteriorPower.ιMulti K p
          (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
            (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) =
        (Equiv.Perm.sign σ) • exteriorPower.ιMulti K p
          (Fin.append (LinearMap.inl K A A ∘ w ∘ k'.succAbove)
            (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ w k') ∘ Fin.cast hsum2.symm) := by
      calc _ = (1 : ℤˣ) • _ := (one_smul _ _).symm
        _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • _ := by rw [Int.units_mul_self]
        _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • _) := mul_smul _ _ _
        _ = _ := by rw [← hperm]
    rw [hinv, Units.smul_def, finShiftCycle_sign k.1 (p - 1 - k.1) hkm,
      ← Int.cast_smul_eq_zsmul K]
    simp [hsign_eq]
  have h1 := LinearMap.congr_fun heq (eEq.symm ω)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply] using h1

omit [FiniteDimensional K A] in
private lemma hookE_pow_embed0 (p : ℕ) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    (derivationExt p (hookE K A) ^ (p - 1)) (hookEmbed0 K A p ω) =
      ((p - 1).factorial : K) • derivationExt p (hookF K A) (hookEmbedP K A p ω) := by
  classical
  have heq : (derivationExt p (hookE K A) ^ (p - 1)).comp (hookEmbed0 K A p) =
      ((p - 1).factorial : K) • ((derivationExt p (hookF K A)).comp (hookEmbedP K A p)) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      hookEmbed0, hookEmbedP, exteriorPower.map_apply_ιMulti,
      derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 (p - 1),
      derivationExt_ιMulti]
    congr 1
    refine Finset.sum_bij (fun S hS ↦ (Finset.univ \ S).min' (by
        have hcard : S.card = p - 1 := (Finset.mem_powersetCard.mp hS).2
        have hpos : 0 < (Finset.univ \ S).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hcard]; omega
        exact Finset.card_pos.mp hpos)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq_min
      have hc1 : S₁.card = p - 1 := (Finset.mem_powersetCard.mp hS₁).2
      have hc2 : S₂.card = p - 1 := (Finset.mem_powersetCard.mp hS₂).2
      have hcard1 : (Finset.univ \ S₁).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ,
          Fintype.card_fin, hc1]; omega
      have hcard2 : (Finset.univ \ S₂).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₂), Finset.card_univ,
          Fintype.card_fin, hc2]; omega
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hcard2
      have h1 : a₁ = a₂ := by
        have hne1 : (Finset.univ \ S₁).Nonempty := by rw [ha₁]; exact Finset.singleton_nonempty a₁
        have hne2 : (Finset.univ \ S₂).Nonempty := by rw [ha₂]; exact Finset.singleton_nonempty a₂
        have hm1 : (Finset.univ \ S₁).min' hne1 = a₁ := by simp [ha₁]
        have hm2 : (Finset.univ \ S₂).min' hne2 = a₂ := by simp [ha₂]
        rw [← hm1, ← hm2, heq_min]
      subst h1
      ext t
      have ht1 : t ∈ Finset.univ \ S₁ ↔ t = a₁ := by rw [ha₁, Finset.mem_singleton]
      have ht2 : t ∈ Finset.univ \ S₂ ↔ t = a₁ := by rw [ha₂, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ht1 ht2
      tauto
    · intro k _
      refine ⟨Finset.univ.erase k, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]⟩, ?_⟩
      have hdiff : Finset.univ \ Finset.univ.erase k = {k} := by
        ext t; simp
      simp [hdiff]
    · intro S hS
      have hcard : S.card = p - 1 := (Finset.mem_powersetCard.mp hS).2
      have hdiff_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hcard]; omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff_card
      have hmin : (Finset.univ \ S).min' (by rw [hk]; exact Finset.singleton_nonempty k) = k := by
        simp [hk]
      rw [hmin]
      congr 1; funext t
      have htS : t ∉ S ↔ t = k := by
        have := Finset.ext_iff.mp hk t
        simpa [Finset.mem_sdiff] using this
      by_cases htk : t = k
      · subst htk
        have hnot : t ∉ S := htS.mpr rfl
        simp [hnot, hookF]
      · have hmem : t ∈ S := by by_contra hnot; exact htk (htS.mp hnot)
        simp [hmem, htk, hookE]
  exact LinearMap.congr_fun heq ω

/-- Helper: abstract dimension-squeeze closing the top Casimir block `T0 = ker(C^2)`. -/
private lemma hook_top_squeeze {T0 H : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p)
    {D0 x0 : Module.End K T0} {xH : Module.End K H} (hc0 : Commute D0 x0)
    (hDp : D0 ^ p = 0) (dim_p dim_p1 : ℕ)
    (hdim_T0 : finrank K T0 = 2 * dim_p + (p - 1) * dim_p1)
    (hdim_H : finrank K H + 2 * dim_p = dim_p1)
    (hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * dim_p)
    (Ψ : H →ₗ[K] BottomLayer D0 (p - 1))
    (hΨ_inj : Function.Injective Ψ)
    (hΨ_eq : ∀ z, Ψ (xH z) = bottomLayerMap D0 x0 hc0 (p - 1) (Ψ z)) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 x0 hc0 (p - 1)) c) ∧
    sdimSP p D0 x0 hc0 = sdim p xH := by
  have hsum_all : finrank K T0 = ∑ c ∈ Finset.Icc 1 p, c * finrank K (BottomLayer D0 c) := by
    have hpow : ((D0 + 1) - 1) ^ p = 0 := by rwa [add_sub_cancel_right]
    rw [finrank_eq_sum_blockCount_of_pow_eq_zero hpow]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_Icc] at hc
    have hbl := finrank_bottomLayer_eq_blockCount (D0 + 1) hc.1
    rw [add_sub_cancel_right] at hbl
    rw [hbl]
  have hIcc1 : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  have hnot2 : p - 1 ∉ Finset.Icc 1 (p - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2] at hsum_all
  rw [hdim_bl_p, hdim_T0] at hsum_all
  have hle : finrank K H ≤ finrank K (BottomLayer D0 (p - 1)) :=
    LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have htarget : 2 * dim_p + (p - 1) * dim_p1 = p * (2 * dim_p) + (p - 1) * finrank K H := by
    have hmul : p * (2 * dim_p) = 2 * dim_p + (p - 1) * (2 * dim_p) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega]
      rw [add_mul, one_mul]
    rw [hmul, ← hdim_H, mul_add]
    ring
  have hge_term : (p - 1) * finrank K H ≤ (p - 1) * finrank K (BottomLayer D0 (p - 1)) :=
    Nat.mul_le_mul_left (p - 1) hle
  have hbl_eq : finrank K (BottomLayer D0 (p - 1)) = finrank K H := by
    have hmul_eq : (p - 1) * finrank K (BottomLayer D0 (p - 1)) = (p - 1) * finrank K H := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul_eq
  have hrest_zero : ∑ c ∈ Finset.Icc 1 (p - 2), c * finrank K (BottomLayer D0 c) = 0 := by omega
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hbl_eq.symm).mp hΨ_inj⟩
  let eΨ : H ≃ₗ[K] BottomLayer D0 (p - 1) := LinearEquiv.ofBijective Ψ hΨ_bij
  have heΨ_eq : ∀ z, eΨ (xH z) = bottomLayerMap D0 x0 hc0 (p - 1) (eΨ z) := hΨ_eq
  constructor
  · intro c
    exact blockCount_conj' xH (bottomLayerMap D0 x0 hc0 (p - 1)) eΨ heΨ_eq c
  · rw [sdimSP, hIcc2, Finset.sum_insert hnot2]
    have hzero_sum : ∑ c ∈ Finset.Icc 1 (p - 2),
        sdimNat p c * sdim p (bottomLayerMap D0 x0 hc0 c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hterm0 := (Finset.sum_eq_zero_iff.mp hrest_zero) c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hdim0 : finrank K (BottomLayer D0 c) = 0 :=
        (Nat.mul_eq_zero.mp hterm0).resolve_left (by omega)
      have _ : Subsingleton (BottomLayer D0 c) := finrank_zero_iff.mp hdim0
      have hs0 : sdim p (bottomLayerMap D0 x0 hc0 c) = 0 := by
        simp [sdim, Module.finrank_zero_of_subsingleton]
      rw [hs0, mul_zero]
    have hsdim_p1 : sdimNat p (p - 1) = 1 := by
      rw [sdimNat, Nat.sub_add_cancel (by omega : 1 ≤ p), hp_odd.neg_one_pow,
        Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one]
      ring
    rw [hzero_sum, add_zero, hsdim_p1, one_mul,
      ← OddPBarrier.sdim_conj p xH (bottomLayerMap D0 x0 hc0 (p - 1)) eΨ heΨ_eq]

/-- Helper: opaque-type weight-step isomorphism, dimension, and `sdim` computation on the top
Casimir block `T0 = ker(C^2)` (keeps `exteriorPower` out of scope for fast elaboration). -/
private lemma hook_top_step_and_sdim {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp]
    [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p)
    (e0 f0 C0 x0 : Module.End K T0) (xp : Module.End K Vp) (xp1 : Module.End K Vp1)
    (π0 : Fin (p + 1) → Module.End K T0)
    (hx0_unip : IsUnipotent x0)
    (hC0_sq : ∀ v : T0, C0 (C0 v) = 0)
    (hC0_e0 : Commute C0 e0)
    (hx0_e0 : Commute x0 e0)
    (hx0_π0 : ∀ i : Fin (p + 1), Commute x0 (π0 i))
    (hπ_sum : ∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v)
    (hπ_idem : ∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩))
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩))
    (hC_maps : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i))
    (h4fe : ∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (h4ef : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (eW0 : Vp ≃ₗ[K] LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩))
    (eWp : Vp ≃ₗ[K] LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩))
    (eWp1 : Vp1 ≃ₗ[K] LinearMap.range (π0 ⟨p - 1, by omega⟩))
    (heW0_x : ∀ ω, (eW0 (xp ω)).1 = x0 (eW0 ω).1)
    (heWp_x : ∀ ω, (eWp (xp ω)).1 = x0 (eWp ω).1)
    (heWp1_x : ∀ z, (eWp1 (xp1 z)).1 = x0 (eWp1 z).1) :
    (∃ eq1p : LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩) ≃ₗ[K]
        LinearMap.range (π0 ⟨p - 1, by omega⟩),
      ∀ v, (eq1p v).1 = (e0 ^ (p - 2)) v.1) ∧
    finrank K T0 = 2 * finrank K Vp + (p - 1) * finrank K Vp1 ∧
    sdim p x0 = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  let T0_i (i : Fin (p + 1)) : Submodule K T0 := LinearMap.range (π0 i)
  have hx0_inv_i : ∀ (i : Fin (p + 1)), ∀ v ∈ T0_i i, x0 v ∈ T0_i i := by
    rintro i _ ⟨v, rfl⟩
    exact ⟨x0 v, LinearMap.congr_fun (hx0_π0 i).eq.symm v⟩
  let x0_i (i : Fin (p + 1)) : Module.End K (T0_i i) := x0.restrict (hx0_inv_i i)
  have hx0_i_unip : ∀ i, IsUnipotent (x0_i i) := fun i ↦ isUnipotent_restrict hx0_unip (hx0_inv_i i)
  let eW : (∀ i : Fin (p + 1), T0_i i) ≃ₗ[K] T0 :=
    LinearEquiv.ofLinearMap
      { toFun := fun v ↦ ∑ i : Fin (p + 1), (v i).1
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
      { toFun := fun w i ↦ ⟨π0 i w, ⟨w, rfl⟩⟩
        map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _) }
      (LinearMap.ext fun w ↦ hπ_sum w)
      (LinearMap.ext fun v ↦ funext fun i ↦ Subtype.ext <| by
        change π0 i (∑ j : Fin (p + 1), (v j).1) = (v i).1
        rw [map_sum, Finset.sum_eq_single i]
        · rcases (v i).2 with ⟨u, hu⟩; rw [← hu, hπ_idem i u]
        · intro j _ hji
          rcases (v j).2 with ⟨u, hu⟩; rw [← hu, hπ_orth i j (Ne.symm hji) u]
        · intro hm; exact (hm (Finset.mem_univ i)).elim)
  have heW_x : ∀ v, eW (LinearMap.piMap x0_i v) = x0 (eW v) := fun v ↦ by
    change ∑ i : Fin (p + 1), x0 (v i).1 = x0 (∑ i : Fin (p + 1), (v i).1)
    rw [map_sum]
  have hstep_iso : ∀ (i : Fin (p + 1)) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ p - 2),
      ∃ eqv : T0_i i ≃ₗ[K] T0_i ⟨i.1 + 1, by omega⟩,
        (∀ v : T0_i i, (eqv v).1 = e0 v.1) ∧
        (∀ v : T0_i i, eqv (x0_i i v) = x0_i ⟨i.1 + 1, by omega⟩ (eqv v)) := fun i hi1 hi2 ↦ by
    let μ : K := ((4 * i.1 * (i.1 + 1) : ℕ) : K)
    have hμ_ne : μ ≠ 0 := by
      have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hdvd; omega
      have h4ne : (4 : K) ≠ 0 := by
        rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
      have hi_ne : (i.1 : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p i.1).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hi1_ne : ((i.1 + 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p (i.1 + 1)).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      simp only [μ, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_ne_zero (mul_ne_zero h4ne hi_ne) hi1_ne
    let g : Module.End K T0 := (-4 * μ⁻¹) • f0 - (4 * μ⁻¹ ^ 2) • (C0 * f0)
    have hinv_mem : ∀ w : T0_i ⟨i.1 + 1, by omega⟩, g w.1 ∈ T0_i i := fun w ↦ by
      have hf_w : f0 w.1 ∈ T0_i i := by
        have hmap := hf_maps ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) w.1 w.2
        have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp)
        rwa [hidx] at hmap
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf_w)
        (Submodule.smul_mem _ _ (hC_maps i _ hf_w))
    let eqv : T0_i i ≃ₗ[K] T0_i ⟨i.1 + 1, by omega⟩ :=
      LinearEquiv.ofLinearMap
        { toFun := fun v ↦ ⟨e0 v.1, he_maps i (by omega) v.1 v.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        { toFun := fun w ↦ ⟨g w.1, hinv_mem w⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        (LinearMap.ext fun w ↦ Subtype.ext <| by
          change e0 (g w.1) = w.1
          have h1 : e0 (g w.1) = (-μ⁻¹) • ((4 : K) • e0 (f0 w.1)) -
              (μ⁻¹ ^ 2) • C0 ((4 : K) • e0 (f0 w.1)) := by
            simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
              map_sub, map_smul, ← Module.End.mul_apply e0 C0, ← hC0_e0.eq,
              Module.End.mul_apply C0 e0, smul_smul]
            ring_nf
          rw [h1, h4ef i (by omega) w.1 w.2, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl,
            map_sub, map_smul, hC0_sq w.1, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul,
            neg_mul, inv_mul_cancel₀ hμ_ne]
          have hμ2 : μ⁻¹ ^ 2 * μ = μ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
          rw [hμ2]; simp [neg_smul, sub_eq_add_neg])
        (LinearMap.ext fun v ↦ Subtype.ext <| by
          change g (e0 v.1) = v.1
          have h1 : g (e0 v.1) = (-μ⁻¹) • ((4 : K) • f0 (e0 v.1)) -
              (μ⁻¹ ^ 2) • C0 ((4 : K) • f0 (e0 v.1)) := by
            simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
              map_smul, smul_smul]
            ring_nf
          rw [h1, h4fe i v.1 v.2, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl,
            map_sub, map_smul, hC0_sq v.1, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul,
            neg_mul, inv_mul_cancel₀ hμ_ne]
          have hμ2 : μ⁻¹ ^ 2 * μ = μ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
          rw [hμ2]; simp [neg_smul, sub_eq_add_neg])
    refine ⟨eqv, fun _ ↦ rfl, fun v ↦ Subtype.ext ?_⟩
    exact LinearMap.congr_fun hx0_e0.eq.symm v.1
  have hmid_iso : ∀ (d : ℕ) (hd : d ≤ p - 2),
      ∃ eqv : T0_i ⟨p - 1 - d, by omega⟩ ≃ₗ[K] T0_i ⟨p - 1, by omega⟩,
        (∀ v, (eqv v).1 = (e0 ^ d) v.1) ∧
        (∀ v, eqv (x0_i _ v) = x0_i ⟨p - 1, by omega⟩ (eqv v)) := fun d ↦ by
    induction d with
    | zero => intro _; exact ⟨LinearEquiv.refl K _, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ d ihd =>
      intro hd
      obtain ⟨eq1, h1_e, h1_x⟩ := hstep_iso ⟨p - 1 - (d + 1), by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨eq2, h2_e, h2_x⟩ := ihd (by omega)
      have hidx : (⟨p - 1 - (d + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p - 1 - d, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      let eqCast : T0_i ⟨p - 1 - (d + 1) + 1, by omega⟩ ≃ₗ[K] T0_i ⟨p - 1 - d, by omega⟩ :=
        LinearEquiv.ofEq _ _ (congrArg T0_i hidx)
      refine ⟨(eq1.trans eqCast).trans eq2, fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [LinearEquiv.trans_apply, h2_e]
        have hval : (eqCast (eq1 v)).1 = e0 v.1 := by change (eq1 v).1 = e0 v.1; exact h1_e v
        rw [hval, ← Module.End.mul_apply, ← pow_succ]
      · simp only [LinearEquiv.trans_apply, h1_x]
        have hcast_x : eqCast (x0_i _ (eq1 v)) = x0_i _ (eqCast (eq1 v)) := Subtype.ext rfl
        rw [hcast_x, h2_x]
  have hsplit_univ : (Finset.univ : Finset (Fin (p + 1))) =
      insert ⟨0, Nat.zero_lt_succ p⟩ (insert ⟨p, Nat.lt_succ_self p⟩
        (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : i.1 = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases hp_eq : i.1 = p
      · exact Or.inr (Or.inl (Fin.ext hp_eq))
      · exact Or.inr (Or.inr ⟨by omega, by have := i.2; omega⟩)
  have hnot_p : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ∉
      Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1) := by simp; omega
  have hnot_0 : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ∉
      insert ⟨p, Nat.lt_succ_self p⟩
        (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1) := by
    simp [Fin.ext_iff]; omega
  have hcard_mid : (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1).card =
      p - 1 := by
    have htot := congrArg Finset.card hsplit_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnot_0,
      Finset.card_insert_of_notMem hnot_p] at htot
    omega
  obtain ⟨eq1p, heq1p_e, _⟩ := hmid_iso (p - 2) le_rfl
  refine ⟨⟨eq1p, heq1p_e⟩, ?_, ?_⟩
  · rw [← eW.finrank_eq, Module.finrank_pi_fintype, hsplit_univ, Finset.sum_insert hnot_0,
      Finset.sum_insert hnot_p, ← eW0.finrank_eq, ← eWp.finrank_eq]
    have hmid_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
        finrank K (T0_i i) = (p - 1) * finrank K Vp1 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
          finrank K (T0_i i) = finrank K Vp1 := fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        obtain ⟨eqv, _, _⟩ := hmid_iso (p - 1 - i.1) (by omega)
        have hidx : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [← (LinearEquiv.ofEq _ _ (congrArg T0_i hidx)).finrank_eq, eqv.finrank_eq,
          ← eWp1.finrank_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_mid, smul_eq_mul]
    rw [hmid_sum]; ring
  · rw [← OddPBarrier.sdim_conj p _ _ eW heW_x, sdim_piMap p x0_i hx0_i_unip, hsplit_univ,
      Finset.sum_insert hnot_0, Finset.sum_insert hnot_p,
      ← OddPBarrier.sdim_conj p _ _ eW0 (fun ω ↦ Subtype.ext (heW0_x ω)),
      ← OddPBarrier.sdim_conj p _ _ eWp (fun ω ↦ Subtype.ext (heWp_x ω))]
    have hmid_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
        sdim p (x0_i i) = ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
          sdim p (x0_i i) = sdim p xp1 := fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        obtain ⟨eqv, _, h_x⟩ := hmid_iso (p - 1 - i.1) (by omega)
        have hidx : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        let eqCast : T0_i ⟨p - 1 - (p - 1 - i.1), by omega⟩ ≃ₗ[K] T0_i i :=
          LinearEquiv.ofEq _ _ (congrArg T0_i hidx)
        rw [← OddPBarrier.sdim_conj p (x0_i ⟨p - 1 - (p - 1 - i.1), by omega⟩) (x0_i i) eqCast
            (fun _ ↦ Subtype.ext rfl),
          OddPBarrier.sdim_conj p _ _ eqv h_x,
          ← OddPBarrier.sdim_conj p _ _ eWp1 (fun z ↦ Subtype.ext (heWp1_x z))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_mid, nsmul_eq_mul]
    rw [hmid_sum]; ring

/-- Helper: opaque-type full proof for the top Casimir block `T0 = ker(C^2)` combining
`hook_top_step_and_sdim` and `hook_top_squeeze` (keeps `exteriorPower` out of scope). -/
private lemma hook_top_abstract_all {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp]
    [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp1 : 1 ≤ p) (hp3 : 3 ≤ p)
    (e0 f0 C0 x0 D0 : Module.End K T0) (xp : Module.End K Vp) (xp1 : Module.End K Vp1)
    (π0 : Fin (p + 1) → Module.End K T0)
    (hx0_unip : IsUnipotent x0) (hcomm : Commute D0 x0)
    (hC0_sq : ∀ v : T0, C0 (C0 v) = 0)
    (hC0_e0 : Commute C0 e0) (hx0_e0 : Commute x0 e0)
    (hx0_π0 : ∀ i : Fin (p + 1), Commute x0 (π0 i))
    (hπ_sum : ∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v)
    (hπ_idem : ∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0)
    (he0_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩))
    (hf0_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩))
    (hC0_pres : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i))
    (h4fe : ∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (h4ef : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (he0_last : ∀ v ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩), e0 v = 0)
    (μ : Vp1 →ₗ[K] Vp) (hμ_surj : Function.Surjective μ)
    (Δ : Vp →ₗ[K] Vp1) (hΔ_inj : Function.Injective Δ) (hμΔ : μ.comp Δ = 0)
    (hker_inv : ∀ z ∈ LinearMap.ker μ, xp1 z ∈ LinearMap.ker μ)
    (hsub_inv : ∀ z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype,
      (xp1.restrict hker_inv) z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    (emb0 : Vp →ₗ[K] T0) (embP : Vp →ₗ[K] T0) (embP1 : Vp1 →ₗ[K] T0)
    (hemb0_inj : Function.Injective emb0) (hembP_inj : Function.Injective embP)
    (hembP1_inj : Function.Injective embP1)
    (hemb0_range : LinearMap.range emb0 = LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩))
    (hembP_range : LinearMap.range embP = LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩))
    (hembP1_range : LinearMap.range embP1 = LinearMap.range (π0 ⟨p - 1, by omega⟩))
    (hemb0_x : ∀ ω, emb0 (xp ω) = x0 (emb0 ω))
    (hembP_x : ∀ ω, embP (xp ω) = x0 (embP ω))
    (hembP1_x : ∀ z, embP1 (xp1 z) = x0 (embP1 z))
    (hD0_p : D0 ^ p = 0) (hD0_p1 : D0 ^ (p - 1) = e0 ^ (p - 1))
    (he0_p1_emb0 : ∀ ω, (e0 ^ (p - 1)) (emb0 ω) = ((p - 1).factorial : K) • embP1 (Δ ω))
    (he0_embP1 : ∀ z, e0 (embP1 z) = embP (μ z))
    (hD0_ker_of_e0 : ∀ z, e0 (embP1 z) = 0 → D0 (embP1 z) = 0)
    (hD0_p2_on_1 : ∀ v ∈ LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩),
      e0 ((e0 ^ (p - 2)) v) = 0 → (D0 ^ (p - 2)) v = (e0 ^ (p - 2)) v) :
    let xH := Submodule.mapQ _ _ (xp1.restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 x0 hcomm (p - 1)) c) ∧
    sdimSP p D0 x0 hcomm = sdim p xH ∧
    sdim p x0 = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  intro xH
  let T0_i (i : Fin (p + 1)) : Submodule K T0 := LinearMap.range (π0 i)
  let eW0 : Vp ≃ₗ[K] T0_i ⟨0, Nat.zero_lt_succ p⟩ :=
    LinearEquiv.ofBijective
      (emb0.codRestrict (T0_i ⟨0, Nat.zero_lt_succ p⟩) fun ω ↦ by
        change emb0 ω ∈ LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩)
        rw [← hemb0_range]; exact ⟨ω, rfl⟩)
      ⟨fun ω₁ ω₂ h ↦ hemb0_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range emb0 := by rwa [hemb0_range]
        rcases hmem with ⟨ω, hω⟩
        exact ⟨ω, Subtype.ext hω⟩⟩
  let eWp : Vp ≃ₗ[K] T0_i ⟨p, Nat.lt_succ_self p⟩ :=
    LinearEquiv.ofBijective
      (embP.codRestrict (T0_i ⟨p, Nat.lt_succ_self p⟩) fun ω ↦ by
        change embP ω ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩)
        rw [← hembP_range]; exact ⟨ω, rfl⟩)
      ⟨fun ω₁ ω₂ h ↦ hembP_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range embP := by rwa [hembP_range]
        rcases hmem with ⟨ω, hω⟩
        exact ⟨ω, Subtype.ext hω⟩⟩
  let eWp1 : Vp1 ≃ₗ[K] T0_i ⟨p - 1, by omega⟩ :=
    LinearEquiv.ofBijective
      (embP1.codRestrict (T0_i ⟨p - 1, by omega⟩) fun z ↦ by
        change embP1 z ∈ LinearMap.range (π0 ⟨p - 1, by omega⟩)
        rw [← hembP1_range]; exact ⟨z, rfl⟩)
      ⟨fun z₁ z₂ h ↦ hembP1_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range embP1 := by rwa [hembP1_range]
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, Subtype.ext hz⟩⟩
  obtain ⟨⟨eq1p, heq1p_e⟩, hdim_T0, hsdim_x0_raw⟩ := hook_top_step_and_sdim p hp3 e0 f0 C0 x0
    xp xp1 π0 hx0_unip hC0_sq hC0_e0 hx0_e0 hx0_π0 hπ_sum hπ_idem hπ_orth
    he0_maps hf0_maps hC0_pres h4fe h4ef eW0 eWp eWp1
    (fun ω ↦ hemb0_x ω) (fun ω ↦ hembP_x ω) (fun z ↦ hembP1_x z)
  let dim_p : ℕ := finrank K Vp
  let dim_p1 : ℕ := finrank K Vp1
  let imDeltaW : Submodule K T0 := (LinearMap.range Δ).map embP1
  have hrange_D0_p1 : LinearMap.range (D0 ^ (p - 1)) = imDeltaW ⊔ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
    have hfact_ne : ((p - 1).factorial : K) ≠ 0 := fact_cast_ne_zero_of_lt_prime p (by omega)
    have he0_pow_W_zero : ∀ (i : Fin (p + 1)), 2 ≤ i.1 → ∀ v : T0, v ∈ T0_i i →
        (e0 ^ (p - 1)) v = 0 := fun i hi2 v hv ↦ by
      have hshift : ∀ (t : ℕ) (ht : i.1 + t ≤ p),
          (e0 ^ t) v ∈ T0_i ⟨i.1 + t, by omega⟩ := fun t ↦ by
        induction t with
        | zero => intro _; exact hv
        | succ t iht =>
          intro ht
          rw [pow_succ', Module.End.mul_apply]
          have hmap := he0_maps ⟨i.1 + t, by omega⟩ (by dsimp only; omega) _ (iht (by omega))
          have hidx : (⟨i.1 + t + 1, by omega⟩ : Fin (p + 1)) = ⟨i.1 + (t + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hmap
      have htop_mem : (e0 ^ (p - i.1)) v ∈ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
        have h1 := hshift (p - i.1) (by have := i.2; omega)
        have hidx : (⟨i.1 + (p - i.1), by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
          Fin.ext (by dsimp only; have := i.2; omega)
        rwa [hidx] at h1
      have hzero1 : (e0 ^ (p - i.1 + 1)) v = 0 := by
        rw [pow_succ', Module.End.mul_apply]
        exact he0_last _ htop_mem
      have hsplit : p - 1 = (p - 1 - (p - i.1 + 1)) + (p - i.1 + 1) := by have := i.2; omega
      rw [hsplit, pow_add, Module.End.mul_apply, hzero1, map_zero]
    rw [hD0_p1]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← hπ_sum v, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi0 : i.1 = 0
      · have hidx : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
        subst hidx
        obtain ⟨ω, hω⟩ := eW0.surjective ⟨π0 ⟨0, Nat.zero_lt_succ p⟩ v, ⟨v, rfl⟩⟩
        have hval : π0 ⟨0, Nat.zero_lt_succ p⟩ v = emb0 ω := (congrArg Subtype.val hω).symm
        rw [hval, he0_p1_emb0 ω]
        exact Submodule.mem_sup_left ⟨((p - 1).factorial : K) • Δ ω,
          Submodule.smul_mem _ _ ⟨ω, rfl⟩, map_smul embP1 _ _⟩
      · by_cases hi1 : i.1 = 1
        · have hidx : i = ⟨p - 1 - (p - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          let w1 : T0_i ⟨p - 1 - (p - 2), by omega⟩ := ⟨π0 _ v, ⟨v, rfl⟩⟩
          have hpow : (e0 ^ (p - 1)) w1.1 = e0 (eq1p w1).1 := by
            have he_pow : e0 ^ (p - 1) = e0 * e0 ^ (p - 2) := by
              rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
            rw [he_pow, Module.End.mul_apply, heq1p_e w1]
          rw [show π0 ⟨p - 1 - (p - 2), by omega⟩ v = w1.1 from rfl, hpow]
          refine Submodule.mem_sup_right ?_
          have hmap := he0_maps ⟨p - 1, by omega⟩ (by dsimp only; omega) _ (eq1p w1).2
          have hidxp : (⟨p - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidxp] at hmap
        · rw [he0_pow_W_zero i (by omega) (π0 i v) ⟨v, rfl⟩]
          exact zero_mem _
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
        refine ⟨(((p - 1).factorial : K)⁻¹) • emb0 ω, ?_⟩
        rw [map_smul, he0_p1_emb0 ω, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul]
      · intro v hv
        obtain ⟨ω, hω⟩ := eWp.surjective ⟨v, hv⟩
        obtain ⟨z, hz⟩ := hμ_surj ω
        let w1 := eq1p.symm (eWp1 z)
        refine ⟨w1.1, ?_⟩
        have hpow : (e0 ^ (p - 1)) w1.1 = e0 (eWp1 z).1 := by
          have hstep : (e0 ^ (p - 2)) w1.1 = (eWp1 z).1 := by
            rw [← heq1p_e w1, eq1p.apply_symm_apply]
          have he_pow : e0 ^ (p - 1) = e0 * e0 ^ (p - 2) := by
            rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
          rw [he_pow, Module.End.mul_apply, hstep]
        rw [hpow]
        change e0 (embP1 z) = v
        rw [he0_embP1 z, hz]
        exact congrArg Subtype.val hω
  have himDeltaW_le : imDeltaW ≤ T0_i ⟨p - 1, by omega⟩ := by
    rintro _ ⟨z, _, rfl⟩
    change embP1 z ∈ LinearMap.range (π0 ⟨p - 1, by omega⟩)
    rw [← hembP1_range]; exact ⟨z, rfl⟩
  have hdisj_top : Disjoint imDeltaW (T0_i ⟨p, Nat.lt_succ_self p⟩) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rcases himDeltaW_le hv1 with ⟨u₁, hu₁⟩
    rcases hv2 with ⟨u₂, hu₂⟩
    have h1 : π0 ⟨p - 1, by omega⟩ v = v := by rw [← hu₁, hπ_idem]
    have h2 : π0 ⟨p - 1, by omega⟩ v = 0 := by
      rw [← hu₂]
      exact hπ_orth ⟨p - 1, by omega⟩ ⟨p, Nat.lt_succ_self p⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) u₂
    exact h1.symm.trans h2
  have hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * dim_p := by
    have hnum_eq : layerNum D0 p = imDeltaW ⊔ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
      rw [layerNum, hrange_D0_p1, inf_eq_right, ← hrange_D0_p1]
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp1, hD0_p]
      rfl
    have hden_bot : layerDen D0 p = ⊥ := by
      ext ⟨v, hv⟩
      simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hD0_p, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    have hbl_eq_num : finrank K (BottomLayer D0 p) = finrank K (layerNum D0 p) :=
      (Submodule.quotEquivOfEqBot _ hden_bot).finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq imDeltaW (T0_i ⟨p, Nat.lt_succ_self p⟩)
    rw [hdisj_top.eq_bot, finrank_bot, add_zero] at hsup
    have him_dim : finrank K imDeltaW = dim_p := by
      dsimp only [imDeltaW, dim_p]
      rw [← (Submodule.equivMapOfInjective embP1 hembP1_inj _).finrank_eq,
        (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm]
    have htop_dim : finrank K (T0_i ⟨p, Nat.lt_succ_self p⟩) = dim_p := eWp.finrank_eq.symm
    rw [hbl_eq_num, hnum_eq, hsup, him_dim, htop_dim]; ring
  have hmem_num_p1 : ∀ z ∈ LinearMap.ker μ, embP1 z ∈ layerNum D0 (p - 1) := fun z hz ↦ by
    have he_zero : e0 (embP1 z) = 0 := by rw [he0_embP1 z, LinearMap.mem_ker.mp hz, map_zero]
    have hker : embP1 z ∈ LinearMap.ker D0 := LinearMap.mem_ker.mpr (hD0_ker_of_e0 z he_zero)
    have hrng : embP1 z ∈ LinearMap.range (D0 ^ (p - 2)) := by
      let w1 := eq1p.symm (eWp1 z)
      refine ⟨w1.1, ?_⟩
      have he_eq : (e0 ^ (p - 2)) w1.1 = embP1 z := by
        rw [← heq1p_e w1, eq1p.apply_symm_apply]; rfl
      rw [hD0_p2_on_1 w1.1 w1.2 (he_eq.symm ▸ he_zero), he_eq]
    exact Submodule.mem_inf.mpr ⟨hker, by simpa [Nat.sub_sub] using hrng⟩
  let f0_num : LinearMap.ker μ →ₗ[K] layerNum D0 (p - 1) :=
    { toFun := fun z ↦ ⟨embP1 z.1, hmem_num_p1 z.1 z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add embP1 _ _)
      map_smul' := fun r z ↦ Subtype.ext (map_smul embP1 r z.1) }
  let Ψ0 : LinearMap.ker μ →ₗ[K] BottomLayer D0 (p - 1) :=
    (layerDen D0 (p - 1)).mkQ.comp f0_num
  have hΨ0_ker : (LinearMap.range Δ).comap (LinearMap.ker μ).subtype ≤ LinearMap.ker Ψ0 := by
    rintro ⟨z, hz⟩ ⟨ω, hω⟩
    rw [LinearMap.mem_ker, show Ψ0 ⟨z, hz⟩ = Submodule.Quotient.mk ⟨embP1 z, hmem_num_p1 z hz⟩
      from rfl, Submodule.Quotient.mk_eq_zero]
    refine ⟨(hmem_num_p1 z hz).1, ?_⟩
    rw [hrange_D0_p1]
    exact Submodule.mem_sup_left ⟨z, ⟨ω, hω⟩, rfl⟩
  let Ψ := Submodule.liftQ _ Ψ0 hΨ0_ker
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have hmem : embP1 z ∈ LinearMap.range (D0 ^ (p - 1)) := by
      have h0 : Submodule.Quotient.mk (p := layerDen D0 (p - 1))
          ⟨embP1 z, hmem_num_p1 z hz⟩ = 0 := hq
      exact ((Submodule.Quotient.mk_eq_zero _).mp h0).2
    rw [hrange_D0_p1, Submodule.mem_sup] at hmem
    rcases hmem with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
    have hproj : π0 ⟨p - 1, by omega⟩ (embP1 z) = π0 ⟨p - 1, by omega⟩ u₁ := by
      rcases hu₂ with ⟨v₂, hv₂⟩
      have h2 : π0 ⟨p - 1, by omega⟩ u₂ = 0 := by
        rw [← hv₂]
        exact hπ_orth ⟨p - 1, by omega⟩ ⟨p, Nat.lt_succ_self p⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) v₂
      rw [← hsum, map_add, h2, add_zero]
    have hself1 : π0 ⟨p - 1, by omega⟩ (embP1 z) = embP1 z := by
      rcases (eWp1 z).2 with ⟨v₁, hv₁⟩
      change π0 ⟨p - 1, by omega⟩ (eWp1 z).1 = (eWp1 z).1
      rw [← hv₁, hπ_idem]
    have hself2 : π0 ⟨p - 1, by omega⟩ u₁ = u₁ := by
      rcases himDeltaW_le hu₁ with ⟨v₁, hv₁⟩
      rw [← hv₁, hπ_idem]
    rw [hself1, hself2] at hproj
    rcases hu₁ with ⟨z', hz', hz'eq⟩
    have hzz' : z = z' := hembP1_inj (hproj.trans hz'eq.symm)
    subst hzz'
    exact hz'
  have hΨ_eq : ∀ q, Ψ (xH q) = bottomLayerMap D0 x0 hcomm (p - 1) (Ψ q) := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    change Submodule.Quotient.mk (p := layerDen D0 (p - 1)) ⟨embP1 _, _⟩ =
      Submodule.Quotient.mk (p := layerDen D0 (p - 1)) ⟨x0 (embP1 z), _⟩
    congr 1; apply Subtype.ext
    exact hembP1_x z
  have hdim_H : finrank K (LinearMap.ker μ ⧸ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype) +
      2 * dim_p = dim_p1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker μ
    rw [LinearMap.range_eq_top.mpr hμ_surj, finrank_top] at hrn
    have hquot := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    have hcomap_dim : finrank K ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = dim_p := by
      have hle : LinearMap.range Δ ≤ LinearMap.ker μ := by
        rintro _ ⟨ω, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hμΔ ω)
      have hmap : Submodule.map (LinearMap.ker μ).subtype
          ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = LinearMap.range Δ := by
        ext z; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_comap]
        exact ⟨by rintro ⟨⟨_, _⟩, hw, rfl⟩; exact hw, fun hw ↦ ⟨⟨z, hle hw⟩, hw, rfl⟩⟩
      rw [(Submodule.equivMapOfInjective (LinearMap.ker μ).subtype Subtype.val_injective
            ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype)).finrank_eq, hmap,
        (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm]
    omega
  obtain ⟨hbc, hsp⟩ := hook_top_squeeze p hp_odd hp3 hcomm hD0_p dim_p dim_p1 hdim_T0 hdim_H
    hdim_bl_p Ψ hΨ_inj hΨ_eq
  exact ⟨hbc, hsp, hsdim_x0_raw⟩

/-- Helper: concrete `D0`/`e0` power and embedding identities on any submodule `T0` of
`⋀[K]^p (A × A)`, parameterized by `T0` and maps to avoid `whnf` unfolding `hookCasimir`. -/
private lemma hook_top_D0_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp1 : 1 ≤ p)
    (hp3 : 3 ≤ p) (T0 : Submodule K (⋀[K]^p (A × A)))
    (e0 D0 : Module.End K T0) (π0 : Fin (p + 1) → Module.End K T0)
    (emb0 embP : (⋀[K]^p A) →ₗ[K] T0) (embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0)
    (he0 : ∀ v : T0, (e0 v).1 = derivationExt p (hookE K A) v.1)
    (hD0 : ∀ v : T0, (D0 v).1 = (extMap p (1 + hookE K A) - 1) v.1)
    (hπ0 : ∀ (i : Fin (p + 1)) (v : T0), (π0 i v).1 = hookProj K A p i v.1)
    (hemb0 : ∀ ω, (emb0 ω).1 = hookEmbed0 K A p ω)
    (hembP : ∀ ω, (embP ω).1 = hookEmbedP K A p ω)
    (hembP1 : ∀ z, (embP1 z).1 = hookEmbedP1 K A p hp1 z) :
    D0 ^ p = 0 ∧
    D0 ^ (p - 1) = e0 ^ (p - 1) ∧
    (∀ ω, (e0 ^ (p - 1)) (emb0 ω) = ((p - 1).factorial : K) • embP1 (hookComul p hp1 ω)) ∧
    (∀ z, e0 (embP1 z) = embP (hookMul p hp1 z)) ∧
    (∀ z, e0 (embP1 z) = 0 → D0 (embP1 z) = 0) ∧
    (∀ v ∈ LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩),
      e0 ((e0 ^ (p - 2)) v) = 0 → (D0 ^ (p - 2)) v = (e0 ^ (p - 2)) v) := by
  let D_amb : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  have hD0_pow_val : ∀ (k : ℕ) (v : T0), ((D0 ^ k) v).1 = (D_amb ^ k) v.1 := fun k ↦ by
    induction k with
    | zero => intro v; rfl
    | succ k ihk =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hD0]
      exact congrArg D_amb (ihk v)
  have he0_pow_val : ∀ (k : ℕ) (v : T0), ((e0 ^ k) v).1 =
      ((derivationExt p (hookE K A)) ^ k) v.1 := fun k ↦ by
    induction k with
    | zero => intro v; rfl
    | succ k ihk =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he0]
      exact congrArg (derivationExt p (hookE K A)) (ihk v)
  have hUe : Commute (hookU K A p) (derivationExt p (hookE K A)) :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hD0_pow_val, hookDP_pow_p_eq_zero p hp3]; rfl
  · apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hD0_pow_val, he0_pow_val, hookDP_pow_p_sub_one p hp3]
  · intro ω; apply Subtype.ext
    rw [he0_pow_val, hemb0, SetLike.val_smul, hembP1,
      hookE_pow_embed0 p hp1 ω, hookF_embedP p hp_odd hp1 ω]
  · intro z; apply Subtype.ext
    rw [he0, hembP1, hembP, hookE_embedP1 p hp1 z]
  · intro z hz; apply Subtype.ext
    have he_zero : derivationExt p (hookE K A) (embP1 z).1 = 0 := by
      rw [← he0]; exact congrArg Subtype.val hz
    have hextE_zero : extMap p (hookE K A) (embP1 z).1 = 0 :=
      hookExtE_on_W_pos p ⟨p - 1, by omega⟩ (by dsimp only; omega)
        (by rw [hembP1, ← hookEmbedP1_range p hp1]; exact ⟨z, rfl⟩)
    rw [hD0, hookDP_decomp p, LinearMap.add_apply, hextE_zero, add_zero, ← hUe.eq,
      Module.End.mul_apply, he_zero, map_zero]; rfl
  · intro v hv he0v; apply Subtype.ext
    rw [hD0_pow_val, he0_pow_val]
    have hv_W : v.1 ∈ hookW K A p ⟨p - 1 - (p - 2), by omega⟩ := by
      rcases hv with ⟨w, rfl⟩; rw [hπ0]; exact hookProj_mem_W p _ w.1
    have hv_extE : extMap p (hookE K A) v.1 = 0 :=
      hookExtE_on_W_pos p ⟨p - 1 - (p - 2), by omega⟩ (by dsimp only; omega) hv_W
    have he_zero : derivationExt p (hookE K A) (((derivationExt p (hookE K A)) ^ (p - 2)) v.1) =
        0 := by rw [← he0_pow_val, ← he0]; exact congrArg Subtype.val he0v
    rw [hookDP_pow_of_extE_zero p (p - 2) hv_extE, hUe.symm.mul_pow (p - 2),
      (hUe.pow_left (p - 2)).pow_right (p - 2) |>.eq.symm, Module.End.mul_apply,
      hookU_pow_of_e_zero p (by omega) (p - 2) he_zero]

/-- Helper: concrete `sl_2` and Casimir invariance facts on `T0 = ker(C^2)`, split out of
`hook_top_summand` to keep kernel `whnf` fast. -/
private lemma hook_top_inv_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    let T0 := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none))
    (∀ v : T0, hookCasimir K A p (hookCasimir K A p v.1) = 0) ∧
    (∀ v ∈ T0, derivationExt p (hookE K A) v ∈ T0) ∧
    (∀ v ∈ T0, derivationExt p (hookF K A) v ∈ T0) ∧
    (∀ v ∈ T0, hookCasimir K A p v ∈ T0) ∧
    (∀ i : Fin (p + 1), ∀ v ∈ T0, hookProj K A p i v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩, v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩, v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨p - 1, by omega⟩, v ∈ T0) := by
  intro T0
  have hC2 : ∀ v : T0, hookCasimir K A p (hookCasimir K A p v.1) = 0 := fun v ↦ by
    have hv := LinearMap.mem_ker.mp v.2
    simpa [hookCasPoly, sq, Module.End.mul_apply] using hv
  have hmem_T0 : ∀ v, hookCasimir K A p (hookCasimir K A p v) = 0 → v ∈ T0 := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simpa [hookCasPoly, sq, Module.End.mul_apply] using hv
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  refine ⟨hC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookE K A)), hCe.eq,
        Module.End.mul_apply (derivationExt p (hookE K A)),
        ← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookE K A)), hCe.eq,
        Module.End.mul_apply (derivationExt p (hookE K A)), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv; exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookF K A)), hCf.eq,
        Module.End.mul_apply (derivationExt p (hookF K A)),
        ← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookF K A)), hCf.eq,
        Module.End.mul_apply (derivationExt p (hookF K A)), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv; exact hmem_T0 _ (by rw [hC2 ⟨v, hv⟩, map_zero])
  · intro i v hv
    have hc := hookProj_commute_of_preserves_W (K := K) (A := A) p
      (hookCasimir_preserves_W (K := K) (A := A) p) i
    exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (hookProj K A p i), hc.eq,
        Module.End.mul_apply (hookProj K A p i),
        ← Module.End.mul_apply (hookCasimir K A p) (hookProj K A p i), hc.eq,
        Module.End.mul_apply (hookProj K A p i), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 0 (by omega)).1 v hv
    have hQ0 : hookQ K 0 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ0]; exact h0
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 0 (by omega)).2 v hv
    have hQ0 : hookQ K 0 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ0]; exact h0
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 1 (by omega)).2 v hv
    have hQ1 : hookQ K 1 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ1]; exact h0

/-- Helper: concrete weight-projector, `sl_2`, and embedding properties on any submodule `T0` of
`⋀[K]^p (A × A)`, parameterized by `T0` and maps to keep elaboration heartbeats low. -/
private lemma hook_top_proj_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp1 : 1 ≤ p) (hp3 : 3 ≤ p)
    {x : Module.End K A} (T0 : Submodule K (⋀[K]^p (A × A)))
    (e0 f0 C0 x0 : Module.End K T0) (π0 : Fin (p + 1) → Module.End K T0)
    (emb0 embP : (⋀[K]^p A) →ₗ[K] T0) (embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0)
    (he0 : ∀ v : T0, (e0 v).1 = derivationExt p (hookE K A) v.1)
    (hf0 : ∀ v : T0, (f0 v).1 = derivationExt p (hookF K A) v.1)
    (hC0 : ∀ v : T0, (C0 v).1 = hookCasimir K A p v.1)
    (hx0 : ∀ v : T0, (x0 v).1 = extMap p (LinearMap.prodMap x x) v.1)
    (hπ0 : ∀ (i : Fin (p + 1)) (v : T0), (π0 i v).1 = hookProj K A p i v.1)
    (hemb0 : ∀ ω, (emb0 ω).1 = hookEmbed0 K A p ω)
    (hembP : ∀ ω, (embP ω).1 = hookEmbedP K A p ω)
    (hembP1 : ∀ z, (embP1 z).1 = hookEmbedP1 K A p hp1 z) :
    Commute C0 e0 ∧
    Commute x0 e0 ∧
    (∀ i : Fin (p + 1), Commute x0 (π0 i)) ∧
    (∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v) ∧
    (∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v) ∧
    (∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0) ∧
    (∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩)) ∧
    (∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩)) ∧
    (∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i)) ∧
    (∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v) ∧
    (∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v) ∧
    (∀ v ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩), e0 v = 0) ∧
    Function.Injective emb0 ∧
    Function.Injective embP ∧
    Function.Injective embP1 ∧
    LinearMap.range emb0 = LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩) ∧
    LinearMap.range embP = LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩) ∧
    LinearMap.range embP1 = LinearMap.range (π0 ⟨p - 1, by omega⟩) ∧
    (∀ ω, emb0 (extMap p x ω) = x0 (emb0 ω)) ∧
    (∀ ω, embP (extMap p x ω) = x0 (embP ω)) ∧
    (∀ z, embP1 (TensorProduct.map (extMap (p - 1) x) x z) = x0 (embP1 z)) := by
  obtain ⟨_, _, _, _, hCe, _, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have hmem_T0_i : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) ↔ v.1 ∈ hookW K A p i := fun i v ↦ by
    constructor
    · rintro ⟨w, rfl⟩; rw [hπ0]; exact hookProj_mem_W p i w.1
    · intro hv; exact ⟨v, Subtype.ext (by rw [hπ0]; exact hookProj_eq_self_of_mem_W p i hv)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hC0, he0, he0, hC0]
    exact LinearMap.congr_fun hCe.eq v.1
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hx0, he0, he0, hx0]
    have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
    exact LinearMap.congr_fun (commute_derivationExt_extMap p hxE).symm.eq v.1
  · intro i
    have hx_pres : ∀ j : Fin (p + 1), ∀ v ∈ hookW K A p j,
        extMap p (LinearMap.prodMap x x) v ∈ hookW K A p j := by
      rintro j _ ⟨z, rfl⟩
      exact ⟨TensorProduct.map (extMap j.1 x) (extMap (p - j.1) x) z,
        (LinearMap.congr_fun (extProdSummand_naturality x x p j) z).symm⟩
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hx0, hπ0, hπ0, hx0]
    exact LinearMap.congr_fun (hookProj_commute_of_preserves_W p hx_pres i).eq v.1
  · intro v; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have hsum : ∑ i : Fin (p + 1), (π0 i v).1 = ∑ i : Fin (p + 1), hookProj K A p i v.1 :=
      Finset.sum_congr rfl fun i _ ↦ hπ0 i v
    rw [hsum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v.1
    simpa [LinearMap.coe_sum, Finset.sum_apply] using this
  · intro i v; apply Subtype.ext
    rw [hπ0, hπ0]; exact hookProj_eq_self_of_mem_W p i (hookProj_mem_W p i v.1)
  · intro i j hij v; apply Subtype.ext
    rw [hπ0, hπ0]; exact hookProj_eq_zero_of_mem_W_ne p hij (hookProj_mem_W p j v.1)
  · intro i hi v hv
    rw [hmem_T0_i, he0]; exact hookE_maps_W p i hi ((hmem_T0_i i v).mp hv)
  · intro i hi v hv
    rw [hmem_T0_i, hf0]; exact hookF_maps_W p i hi ((hmem_T0_i i v).mp hv)
  · intro i v hv
    rw [hmem_T0_i, hC0]; exact hookCasimir_preserves_W p i ((hmem_T0_i i v).mp hv)
  · intro i v hv; apply Subtype.ext
    rw [SetLike.val_smul, hf0, he0, Submodule.coe_sub, hC0, SetLike.val_smul]
    exact hook_four_fe_on_W p i ((hmem_T0_i i v).mp hv)
  · intro i hi v hv; apply Subtype.ext
    rw [SetLike.val_smul, he0, hf0, Submodule.coe_sub, hC0, SetLike.val_smul]
    have h1 := hook_four_ef_on_W p ⟨i.1 + 1, by omega⟩ (by dsimp only; omega)
      ((hmem_T0_i _ v).mp hv)
    simpa only [Nat.add_sub_cancel] using h1
  · intro v hv; apply Subtype.ext
    rw [he0]; exact hookE_on_W_last p ((hmem_T0_i _ v).mp hv)
  · intro ω₁ ω₂ h
    exact hookEmbed0_injective p (by rw [← hemb0, ← hemb0]; exact congrArg Subtype.val h)
  · intro ω₁ ω₂ h
    exact hookEmbedP_injective p (by rw [← hembP, ← hembP]; exact congrArg Subtype.val h)
  · intro z₁ z₂ h
    exact hookEmbedP1_injective p hp1 (by rw [← hembP1, ← hembP1]; exact congrArg Subtype.val h)
  · ext v; rw [hmem_T0_i, ← hookEmbed0_range]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, by rw [← hemb0]; exact congrArg Subtype.val hω⟩,
      fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext (by rw [hemb0]; exact hω)⟩⟩
  · ext v; rw [hmem_T0_i, ← hookEmbedP_range]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, by rw [← hembP]; exact congrArg Subtype.val hω⟩,
      fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext (by rw [hembP]; exact hω)⟩⟩
  · ext v; rw [hmem_T0_i, ← hookEmbedP1_range p hp1]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hembP1]; exact congrArg Subtype.val hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext (by rw [hembP1]; exact hz)⟩⟩
  · intro ω; apply Subtype.ext; rw [hemb0, hx0, hemb0]; exact (hookEmbed0_equivariant p x ω).symm
  · intro ω; apply Subtype.ext; rw [hembP, hx0, hembP]; exact (hookEmbedP_equivariant p x ω).symm
  · intro z; apply Subtype.ext
    rw [hembP1, hx0, hembP1]; exact (hookEmbedP1_equivariant p hp1 x z).symm

/-- Helper (Phase 3B): on the top Casimir block `T_top = ker(C^2)`, `F_{p - 1}(T_top) ≃ₗ H`
`x`-equivariantly, `sdimSP(T_top) = sdim(xH)`, and
`sdim(x_0) = 2 * sdim(Λ^p A) - sdim(A) * sdim(Λ^(p - 1) A)`. -/
private lemma hook_top_summand (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x)
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      extMap p (LinearMap.prodMap x x) v ∈
        LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      (extMap p (1 + hookE K A) - 1) v ∈
        LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv))
    (hp1 : 1 ≤ p)
    (hker_inv : ∀ z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1),
      TensorProduct.map (extMap (p - 1) x) x z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1))
    (hsub_inv : ∀ z ∈ (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
        (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype,
      ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈
        (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype) :
    let xH := Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv)
      hsub_inv
    (∀ c : ℕ, blockCount xH c =
      blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
        ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm = sdim p xH ∧
    sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) =
      2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x) := by
  intro xH
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hp_ne2 : p ≠ 2 := by omega
  have hinv := hook_top_inv_facts (K := K) (A := A) p hp_odd hp3
  let T0 := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none))
  let e0 : Module.End K T0 := (derivationExt p (hookE K A)).restrict hinv.2.1
  let f0 : Module.End K T0 := (derivationExt p (hookF K A)).restrict hinv.2.2.1
  let C0 : Module.End K T0 := (hookCasimir K A p).restrict hinv.2.2.2.1
  let π0 (i : Fin (p + 1)) : Module.End K T0 := (hookProj K A p i).restrict (hinv.2.2.2.2.1 i)
  let emb0 : (⋀[K]^p A) →ₗ[K] T0 :=
    (hookEmbed0 K A p).codRestrict T0 fun ω ↦
      hinv.2.2.2.2.2.1 _ (by rw [← hookEmbed0_range]; exact ⟨ω, rfl⟩)
  let embP : (⋀[K]^p A) →ₗ[K] T0 :=
    (hookEmbedP K A p).codRestrict T0 fun ω ↦
      hinv.2.2.2.2.2.2.1 _ (by rw [← hookEmbedP_range]; exact ⟨ω, rfl⟩)
  let embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0 :=
    (hookEmbedP1 K A p hp1).codRestrict T0 fun z ↦
      hinv.2.2.2.2.2.2.2 _ (by rw [← hookEmbedP1_range p hp1]; exact ⟨z, rfl⟩)
  have hD0 := hook_top_D0_facts p hp_odd hp1 hp3 T0 e0
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv) π0 emb0 embP embP1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpr := hook_top_proj_facts p hp1 hp3 T0 e0 f0 C0
    ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) π0 emb0 embP embP1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have habs := hook_top_abstract_all
    (T0 := T0) (Vp := ⋀[K]^p A) (Vp1 := (⋀[K]^(p - 1) A) ⊗[K] A)
    p hp_odd hp1 hp3 e0 f0 C0
    ((extMap p (LinearMap.prodMap x x)).restrict hx_inv)
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
    (extMap p x) (TensorProduct.map (extMap (p - 1) x) x) π0
    (isUnipotent_restrict (isUnipotent_extMap p (isUnipotent_prodMap hx hx) p) hx_inv) hcomm
    (fun v ↦ Subtype.ext (hinv.1 v))
    hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hpr.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.1
    (hookMul (K := K) (A := A) p hp1) (hookMul_surjective p hp1)
    (hookComul (K := K) (A := A) p hp1) (hookComul_injective p hp1) (hookMul_comp_hookComul p hp1)
    hker_inv hsub_inv emb0 embP embP1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hD0.1 hD0.2.1 hD0.2.2.1 hD0.2.2.2.1 hD0.2.2.2.2.1 hD0.2.2.2.2.2
  refine ⟨habs.1, habs.2.1, ?_⟩
  rw [habs.2.2, sdim_tensorMap p hp_ne2 (isUnipotent_extMap p hx (p - 1)) hx,
    Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one]
  ring

/-- Helper: abstract assembly of `hook_check_claim1` from a primary decomposition, keeping the
ambient exterior-power spaces opaque so `isDefEq` never unfolds `CliffordAlgebra`. -/
private lemma hook_assemble_from_decomp {V₁ V₂ H : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (p : ℕ) [Fact p.Prime] [CharP K p] {Q : HookIdx p → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {D₁ x₁ : Module.End K V₁} {D₂ x₂ : Module.End K V₂} {xH : Module.End K H}
    {Di xi : ∀ i, Module.End K (Q i)}
    (hc₁ : Commute D₁ x₁) (hc₂ : Commute D₂ x₂) (hci : ∀ i, Commute (Di i) (xi i))
    (hxi_unip : ∀ i, IsUnipotent (xi i))
    (eExt : V₁ ≃ₗ[K] V₂) (heExt_D : ∀ z, eExt (D₁ z) = D₂ (eExt z))
    (heExt_x : ∀ z, eExt (x₁ z) = x₂ (eExt z))
    (eDec : (∀ i, Q i) ≃ₗ[K] V₂)
    (hD_inter : ∀ v, eDec (LinearMap.piMap Di v) = D₂ (eDec v))
    (hx_inter : ∀ v, eDec (LinearMap.piMap xi v) = x₂ (eDec v))
    (htop_bc : ∀ c, blockCount xH c =
      blockCount (bottomLayerMap (Di none) (xi none) (hci none) (p - 1)) c)
    (htop_sp : sdimSP p (Di none) (xi none) (hci none) = sdim p xH)
    (hnontop_bc : ∀ k c,
      blockCount (bottomLayerMap (Di (some k)) (xi (some k)) (hci (some k)) (p - 1)) c = 0)
    (hnontop_sp : ∀ k,
      sdimSP p (Di (some k)) (xi (some k)) (hci (some k)) = -sdim p (xi (some k)))
    (eCC s0 : ZMod p) (heCC : eCC = -sdim p x₂) (hs0 : sdim p (xi none) = s0) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D₁ x₁ hc₁ (p - 1)) c) ∧
    sdimSP p D₁ x₁ hc₁ - eCC = sdim p xH + s0 := by
  constructor
  · intro c
    rw [blockCount_bottomLayerMap_conj hc₁ hc₂ eExt heExt_D heExt_x,
      ← blockCount_bottomLayerMap_conj (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
      blockCount_bottomLayerMap_piMap hci, Fintype.sum_option]
    have hzero : ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)},
        blockCount (bottomLayerMap (Di (some k)) (xi (some k)) (hci (some k)) (p - 1)) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hnontop_bc k c
    rw [hzero, add_zero]
    exact htop_bc c
  · have hsdimSP_eq : sdimSP p D₁ x₁ hc₁ =
        sdim p xH - ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [sdimSP_conj p hc₁ hc₂ eExt heExt_D heExt_x,
        ← sdimSP_conj p (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
        sdimSP_piMap p hci hxi_unip, Fintype.sum_option, htop_sp]
      have hsum : ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)},
          sdimSP p (Di (some k)) (xi (some k)) (hci (some k)) =
          -(∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hnontop_sp k
      rw [hsum, sub_eq_add_neg]
    have hsdim2_eq : sdim p x₂ = s0 +
        ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [← OddPBarrier.sdim_conj p _ _ eDec hx_inter, sdim_piMap p xi hxi_unip, Fintype.sum_option,
        hs0]
    rw [hsdimSP_eq, heCC, sub_neg_eq_add, hsdim2_eq]
    ring

/-- **Hook-check Claim 1** (`results/half-spin-oddp-hook-check.md` §1, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and finite-dimensional `A` with unipotent
`x : End_K(A)`:
on `T = Λ^p(A ⊗ K²)` with commuting operators `x_T = Λ^p(x ⊗ 1)` and `y_T = Λ^p(1 ⊗ J_2)`
(`D = y_T - 1`):
1. `μ ∘ Δ = 0` on `Λ^p A`, and both `Δ` and `μ` are `x`-equivariant.
2. `H = ker μ / im Δ` is `x`-equivariantly isomorphic to the `(p - 1)`-th layer
   `F_{p - 1}(Λ^p(A ⊠ J_2^P))` (hence identical full Jordan type).
3. `e_CC = e_H` in `ZMod p`, where
   `e_CC = sdimSP p D x_T - [t^p] P̄_A(-t)^2` and
   `e_H = sdim p x_H - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x)`. -/
theorem hook_check_claim1 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) :
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    let xT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))
    let yT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
    let D : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) := yT - 1
    have hcomm : Commute D xT := commute_hook_D_xT p x
    have hker_inv : ∀ z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1),
        TensorProduct.map (extMap (p - 1) x) x z ∈
          LinearMap.ker (hookMul (K := K) (A := A) p hp1) := fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [hookMul_equivariant, hz, map_zero]
    have hsub_inv : ∀ z ∈ (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype,
        ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈
          (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
            (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype := by
      rintro ⟨z, hz⟩ ⟨ω, hω⟩
      exact ⟨extMap p x ω, by
        change hookComul p hp1 (extMap p x ω) = TensorProduct.map (extMap (p - 1) x) x z
        rw [← hookComul_equivariant, hω]; rfl⟩
    let xH : Module.End K (LinearMap.ker (hookMul (K := K) (A := A) p hp1) ⧸
        (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype) :=
      Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D xT hcomm (p - 1)) c) ∧
    sdimSP p D xT hcomm - (ccExpectedPoly p x 2).coeff p =
      sdim p xH - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x) := by
  intro hp1 xT yT D hcomm hker_inv hsub_inv xH
  -- Step 1: Transport `(D, xT)` from `Λ^p(A ⊗ K²)` to `(DP, xP)` on `Λ^p(A × A)`.
  let eAU := tensorFinTwoEquiv K A
  let eExt : (⋀[K]^p (A ⊗[K] (Fin 2 → K))) ≃ₗ[K] (⋀[K]^p (A × A)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map p eAU.toLinearMap)
      (exteriorPower.map p eAU.symm.toLinearMap)
      (by
        rw [← exteriorPower.map_comp]
        have h : eAU.toLinearMap.comp eAU.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; simp
        rw [h, exteriorPower.map_id])
      (by
        rw [← exteriorPower.map_comp]
        have h : eAU.symm.toLinearMap.comp eAU.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; simp
        rw [h, exteriorPower.map_id])
  let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
  let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  have heExt_x : ∀ z, eExt (xT z) = xP (eExt z) := fun z ↦ by
    change (exteriorPower.map p eAU.toLinearMap).comp (exteriorPower.map p _) z =
      (exteriorPower.map p _).comp (exteriorPower.map p eAU.toLinearMap) z
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, tensorFinTwoEquiv_intertwine_x]
  have heExt_D : ∀ z, eExt (D z) = DP (eExt z) := fun z ↦ by
    have hy : eExt (yT z) = extMap p (1 + hookE K A) (eExt z) := by
      change (exteriorPower.map p eAU.toLinearMap).comp (exteriorPower.map p _) z =
        (exteriorPower.map p _).comp (exteriorPower.map p eAU.toLinearMap) z
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, tensorFinTwoEquiv_intertwine_y]
    simp only [D, DP, LinearMap.sub_apply, Module.End.one_apply, map_sub, hy]
  have hcommP : Commute DP xP := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro w
    have h1 := congrArg eExt (LinearMap.congr_fun hcomm.eq (eExt.symm w))
    simp only [Module.End.mul_apply] at h1 ⊢
    rw [heExt_D, heExt_x, heExt_x, heExt_D, eExt.apply_symm_apply] at h1
    exact h1
  -- Step 2: Primary decomposition under the Casimir operator `C`.
  obtain ⟨hxC, hDC, hcop, hann⟩ := hook_casimir_annihilates (A := A) p hp_odd x
  obtain ⟨eDec, _, hDec_comm⟩ := primary_decomp_of_pairwise_coprime (hookCasimir K A p)
    (hookCasPoly K p) hcop hann
  obtain ⟨hx_inv, hx_inter⟩ := hDec_comm xP hxC
  obtain ⟨hD_inv, hD_inter⟩ := hDec_comm DP hDC
  let Di (i : HookIdx p) : Module.End K _ := DP.restrict (hD_inv i)
  let xi (i : HookIdx p) : Module.End K _ := xP.restrict (hx_inv i)
  have hcomm_i : ∀ i : HookIdx p, Commute (Di i) (xi i) := fun i ↦ by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    apply Subtype.ext
    exact LinearMap.congr_fun hcommP.eq v.1
  have hxP_unip : IsUnipotent xP := isUnipotent_extMap p (isUnipotent_prodMap hx hx) p
  have hxi_unip : ∀ i : HookIdx p, IsUnipotent (xi i) := fun i ↦
    isUnipotent_restrict hxP_unip (hx_inv i)
  have htop := hook_top_summand p hp_odd hx (hx_inv none) (hD_inv none) (hcomm_i none)
    hp1 hker_inv hsub_inv
  have hnontop := fun k ↦ hook_nontop_summand p hp_odd hx k (hx_inv (some k))
    (hD_inv (some k)) (hcomm_i (some k))
  -- Step 3: Assemble both goals from the primary decomposition.
  have hres := hook_assemble_from_decomp p hcomm hcommP hcomm_i hxi_unip eExt heExt_D heExt_x
    eDec hD_inter hx_inter htop.1 htop.2.1 (fun k c ↦ (hnontop k).1 c) (fun k ↦ (hnontop k).2)
    ((ccExpectedPoly p x 2).coeff p)
    (2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x))
    (ccExpectedPoly_two_coeff_eq_neg_sdim p hp_odd hx) htop.2.2
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  ring

end HookCheckClaim1

end OddPJordan
