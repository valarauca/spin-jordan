module

public import OddPJordan.TenHeller

set_option linter.style.header false

/-!
# Theorem T (`Ten_{C_p}^{C_{p^{i+2}}}(J_{p^i + 1})`)

Formalizes **Theorem T (Theorem 5)** from `results/half-spin-oddp-tx-proof.md` §§3.1–3.4
(`2d094b2`), independently refereed and verified line-by-line in
`results/half-spin-oddp-tx-referee.md` (`87c68b4`):

For every odd prime `p`, field `K` of characteristic `p`, and integer `i ≥ 1` (with `q = p ^ i`),
$$
  \mathrm{Ten}_{C_{p^{i+1}}}^{C_{p^{i+2}}}(J_{q + 1})
  \;\equiv\;
  J_{p^2 q - p + 2} \;\oplus\; J_{p q - 1} \pmod{I_p}.
$$

In particular, both non-`p`-divisible Jordan blocks (`p^2 q - p + 2` and `p q - 1`) have **even**
size, verifying the odd-characteristic parity property for `Ten(J_{p^i + 1})`.

## Structure

1. **Coordinate-`0` `lemmaZ` bridge (`CoordZeroLemmaZ`)**: splits coordinate `0` off from
   `{j : Fin p // j ≠ 0}` via `prodFunEquivTensor` and transports `lemmaZ` (`LayerFunctors.lean`)
   to `coordAct 0` endomorphisms factoring through `j2Proj`, `j2Incl`, or `shift K 2`.
2. **Top layer `c = p` (`TopLayer`, §3.1)**: evaluates `X ^ (p - 1)` via the finite-difference
   identity and Fermat's Little Theorem, exhibits the `(p * q + 1)`-dimensional unipotent block
   `M' ≅ J_{p * q + 1}` with `range (X ^ (p - 1)) ⊆ M'` of dimension `p * q - p + 2`, and applies
   `blockCount_restrict_jordanBlock` to get `F_p(u) ≅ J_{p * q - p + 2}`.
3. **Lower layers `1 ≤ c ≤ p - 1` (`LowerLayers`, §3.3)**: decomposes `shift K (q + 1) = a + b + c`,
   kills `a` and `c` on `F_c` via `lemmaZ` (`u` agrees with `u' = tenOp (1 + b)` on `F_c`), and
   evaluates `u'` on the endpoint-support decomposition `Q_empty ⊕ Q_univ ⊕ Q_mid` using
   `tenHeller_J_sub_one`, `tenOp_jordanBlock_two_sameModIp`, and
   `twistedCyclicOp_conj_cyclicIndOp` + `inIp_of_cyclic_pieces`.
4. **Triangular reconstruction (`TheoremTMain`, §3.4)**: applies
   `sameModIp_of_bottomLayer_sameModIp` (`LayerFunctors.lean`) at `s = p ^ (i + 1) = p * q` to
   deduce `theoremT` and `theoremT_even_parity`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section CoordZeroLemmaZ

variable {K : Type*} [Field K]

private lemma noncommProd_pow {α R : Type*} [Monoid R]
    (S : Finset α) (f : α → R) (hcomm : (S : Set α).Pairwise (Function.onFun Commute f)) (m : ℕ) :
    S.noncommProd f hcomm ^ m =
      S.noncommProd (fun a ↦ f a ^ m)
        (fun _ ha _ hb hne ↦ (hcomm ha hb hne).pow_left m |>.pow_right m) := by
  induction S using Finset.cons_induction with
  | empty =>
    have h1 : (∅ : Finset α).noncommProd f hcomm = 1 := Finset.noncommProd_empty _ _
    have h2 : (∅ : Finset α).noncommProd (fun a ↦ f a ^ m)
        (fun a ha b hb hne ↦ (hcomm ha hb hne).pow_left m |>.pow_right m) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h1, h2, one_pow]
  | cons a S ha ih =>
    have hcommS : (S : Set α).Pairwise (Function.onFun Commute f) :=
      fun x hx y hy hne ↦ hcomm (Finset.mem_cons_of_mem hx) (Finset.mem_cons_of_mem hy) hne
    have hca : Commute (f a) (S.noncommProd f hcommS) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb ↦
        hcomm (Finset.mem_cons_self a S) (Finset.mem_cons_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have h1 : (Finset.cons a S ha).noncommProd f hcomm = f a * S.noncommProd f hcommS :=
      Finset.noncommProd_cons _ _ _ _ _
    have h2 : (Finset.cons a S ha).noncommProd (fun b ↦ f b ^ m)
          (fun x hx y hy hne ↦ (hcomm hx hy hne).pow_left m |>.pow_right m) =
        f a ^ m * S.noncommProd (fun b ↦ f b ^ m)
          (fun x hx y hy hne ↦ (hcommS hx hy hne).pow_left m |>.pow_right m) :=
      Finset.noncommProd_cons _ _ _ _ _
    rw [h1, h2, hca.mul_pow, ih hcommS]

private lemma noncommProd_eq_one {α R : Type*} [Monoid R]
    (S : Finset α) (f : α → R) (hcomm : (S : Set α).Pairwise (Function.onFun Commute f))
    (h1 : ∀ a ∈ S, f a = 1) : S.noncommProd f hcomm = 1 := by
  induction S using Finset.cons_induction with
  | empty => exact Finset.noncommProd_empty _ _
  | cons a S ha ih =>
    have hcommS : (S : Set α).Pairwise (Function.onFun Commute f) :=
      fun x hx y hy hne ↦ hcomm (Finset.mem_cons_of_mem hx) (Finset.mem_cons_of_mem hy) hne
    have hc : (Finset.cons a S ha).noncommProd f hcomm = f a * S.noncommProd f hcommS :=
      Finset.noncommProd_cons _ _ _ _ _
    rw [hc, h1 a (Finset.mem_cons_self a S), one_mul,
      ih hcommS (fun b hb ↦ h1 b (Finset.mem_cons_of_mem hb))]

private lemma blockCount_bottomLayerMap_congr {M : Type*} [AddCommGroup M] [Module K M]
    {D₁ D₂ x : Module.End K M} (hD : D₁ = D₂)
    (h1 : Commute D₁ x) (h2 : Commute D₂ x) (c d : ℕ) :
    blockCount (bottomLayerMap D₁ x h1 c) d = blockCount (bottomLayerMap D₂ x h2 c) d := by
  subst hD; rfl

theorem dCoordAct_pairwise' {ι : Type*} [DecidableEq ι]
    (d : ι → ℕ) (f : ∀ j : ι, Module.End K (Fin (d j) → K)) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute (fun j ↦ dCoordAct d j (f j))) :=
  fun _ _ _ _ hne ↦ dCoordAct_comm d hne _ _

/-- Index bijection separating coordinate `0` from the remaining `p - 1` coordinates. -/
def split0Idx (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (Fin p → Fin n) ≃ Fin n × ({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n) where
  toFun α := (α ⟨0, hp⟩, fun j ↦ α j.1)
  invFun x j := if h : j = ⟨0, hp⟩ then x.1 else x.2 ⟨j, h⟩
  left_inv α := funext fun j ↦ by
    by_cases h : j = ⟨0, hp⟩
    · subst h; simp
    · simp [h]
  right_inv x := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

/-- Linear equivalence `((Fin p → Fin n) → K) ≃ₗ[K] (Fin n → K) ⊗[K] ((Rest → Fin n) → K)`
separating coordinate `0`. -/
noncomputable def split0Equiv (K : Type*) [Field K] (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ((Fin p → Fin n) → K) ≃ₗ[K]
      (Fin n → K) ⊗[K] (({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n) → K) :=
  let eIdx : ((Fin p → Fin n) → K) ≃ₗ[K] (Fin n × ({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n) → K) :=
    { toFun := fun v x ↦ v ((split0Idx p hp n).symm x)
      invFun := fun w α ↦ w (split0Idx p hp n α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v ((split0Idx p hp n).left_inv α)
      right_inv := fun w ↦ funext fun x ↦ congrArg w ((split0Idx p hp n).right_inv x) }
  eIdx.trans (prodFunEquivTensor K (Fin n) ({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n))

private lemma split0Idx_lin_coordAct_zero (p : ℕ) (hp : 0 < p) (n : ℕ)
    (φ : Module.End K (Fin n → K)) (v : (Fin p → Fin n) → K) :
    (fun x : Fin n × ({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n) ↦
        coordAct ⟨0, hp⟩ φ v ((split0Idx p hp n).symm x)) =
      prodFunOp φ (1 : Module.End K (({j : Fin p // j ≠ ⟨0, hp⟩} → Fin n) → K))
        (fun x ↦ v ((split0Idx p hp n).symm x)) := by
  funext ⟨a, r⟩
  dsimp only [coordAct, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
  symm
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp only [Module.End.one_apply, Pi.single_eq_same, mul_one]
    have h0 : (split0Idx p hp n).symm (a, r) ⟨0, hp⟩ = a := by simp [split0Idx]
    rw [h0]
    refine congrArg (fun α ↦ φ (Pi.single y 1) a * v α) (funext fun j ↦ ?_)
    by_cases hj : j = ⟨0, hp⟩
    · subst hj; simp [split0Idx]
    · simp [split0Idx, hj]
  · intro s _ hsr
    simp [Module.End.one_apply, Pi.single_eq_of_ne (Ne.symm hsr)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma split0Idx_lin_coordAct_rest (p : ℕ) (hp : 0 < p) (n : ℕ)
    (j : {l : Fin p // l ≠ ⟨0, hp⟩}) (h : Module.End K (Fin n → K))
    (v : (Fin p → Fin n) → K) :
    (fun x : Fin n × ({l : Fin p // l ≠ ⟨0, hp⟩} → Fin n) ↦
        coordAct j.1 h v ((split0Idx p hp n).symm x)) =
      prodFunOp (1 : Module.End K (Fin n → K))
        (dCoordAct (fun _ : {l : Fin p // l ≠ ⟨0, hp⟩} ↦ n) j h)
        (fun x ↦ v ((split0Idx p hp n).symm x)) := by
  funext ⟨a, r⟩
  dsimp only [coordAct, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
  symm
  rw [Finset.sum_eq_single a]
  · simp only [Module.End.one_apply, Pi.single_eq_same, one_mul]
    have hcoeff : ∀ s : {l : Fin p // l ≠ ⟨0, hp⟩} → Fin n,
        dCoordAct (fun _ ↦ n) j h (Pi.single s 1) r =
          if ∀ i : {l : Fin p // l ≠ ⟨0, hp⟩}, i ≠ j → r i = s i then
            h (Pi.single (s j) 1) (r j)
          else 0 := fun s ↦ by
      dsimp only [dCoordAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hcond : ∀ i : {l : Fin p // l ≠ ⟨0, hp⟩}, i ≠ j → r i = s i
      · simp only [eq_true hcond, ↓reduceIte]
        rw [Finset.sum_eq_single (s j)]
        · have heq : Function.update r j (s j) = s := by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · rw [Function.update_of_ne hij]; exact hcond i hij
          rw [heq, Pi.single_eq_same, mul_one]
        · intro y _ hy
          have hne : Function.update r j y ≠ s := fun heq ↦ by
            have := congrFun heq j
            simp only [Function.update_self] at this
            exact hy this
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [eq_false hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : Function.update r j y ≠ s := fun heq ↦ hcond fun i hij ↦ by
          have := congrFun heq i; rwa [Function.update_of_ne hij] at this
        rw [Pi.single_eq_of_ne hne, mul_zero]
    have hite : ∀ s : {l : Fin p // l ≠ ⟨0, hp⟩} → Fin n,
        dCoordAct (fun _ ↦ n) j h (Pi.single s 1) r * v ((split0Idx p hp n).symm (a, s)) =
          if ∀ i : {l : Fin p // l ≠ ⟨0, hp⟩}, i ≠ j → r i = s i then
            h (Pi.single (s j) 1) (r j) * v ((split0Idx p hp n).symm (a, s))
          else 0 := fun s ↦ by
      rw [hcoeff s]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun s _ ↦ hite s, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun y _ ↦ Function.update r j y) ?_ ?_ ?_ ?_
    · intro y _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i hij ↦ (Function.update_of_ne hij _ _).symm⟩
    · intro y₁ _ y₂ _ hEq
      have := congrFun hEq j; simpa using this
    · intro s hs
      refine ⟨s j, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]; exact (Finset.mem_filter.mp hs).2 i hij
    · intro y _
      simp only [Function.update_self]
      congr 1
      · simp only [split0Idx, Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte]
      · congr 1; funext i
        by_cases hi0 : i = ⟨0, hp⟩
        · subst hi0; simp [Function.update_of_ne (Ne.symm j.2), split0Idx]
        · by_cases hij : i = j.1
          · subst hij
            simp only [split0Idx, Equiv.coe_fn_symm_mk, hi0, ↓reduceDIte, Function.update_self]
          · have hne : (⟨i, hi0⟩ : {l : Fin p // l ≠ ⟨0, hp⟩}) ≠ j :=
              fun heq ↦ hij (congrArg Subtype.val heq)
            simp [split0Idx, hi0, Function.update_of_ne hij, Function.update_of_ne hne]
  · intro x _ hxa
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [Module.End.one_apply, Pi.single_eq_of_ne (Ne.symm hxa)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `split0Equiv` intertwines `coordAct 0 φ` with `TensorProduct.map φ LinearMap.id`. -/
theorem split0Equiv_coordAct_zero (p : ℕ) (hp : 0 < p) (n : ℕ)
    (φ : Module.End K (Fin n → K)) (v : (Fin p → Fin n) → K) :
    split0Equiv K p hp n (coordAct ⟨0, hp⟩ φ v) =
      TensorProduct.map φ LinearMap.id (split0Equiv K p hp n v) := by
  dsimp only [split0Equiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [split0Idx_lin_coordAct_zero, prodFunEquivTensor_map]
  rfl

/-- `split0Equiv` intertwines `∏_j coordAct j h` with `h ⊗ ∏_{j ≠ 0} dCoordAct j h`. -/
theorem split0Equiv_prod_coordAct (p : ℕ) (hp : 0 < p) (n : ℕ)
    (h : Module.End K (Fin n → K)) (v : (Fin p → Fin n) → K) :
    split0Equiv K p hp n
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h)
          (coordAct_pairwise h Finset.univ) v) =
      TensorProduct.map h
        (Finset.univ.noncommProd
          (fun j : {l : Fin p // l ≠ ⟨0, hp⟩} ↦ dCoordAct (fun _ ↦ n) j h)
          (dCoordAct_pairwise' (fun _ ↦ n) (fun _ ↦ h) Finset.univ))
        (split0Equiv K p hp n v) := by
  let Rest := {l : Fin p // l ≠ ⟨0, hp⟩}
  let emb : Rest ↪ Fin p := ⟨Subtype.val, Subtype.val_injective⟩
  have hstep_rest : ∀ (j : Rest) (w : (Fin p → Fin n) → K),
      split0Equiv K p hp n (coordAct j.1 h w) =
        TensorProduct.map LinearMap.id (dCoordAct (fun _ : Rest ↦ n) j h)
          (split0Equiv K p hp n w) := fun j w ↦ by
    dsimp only [split0Equiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [split0Idx_lin_coordAct_rest, prodFunEquivTensor_map]
    rfl
  have hrest_prod : ∀ (S : Finset Rest) (w : (Fin p → Fin n) → K),
      split0Equiv K p hp n
          ((S.map emb).noncommProd (fun j : Fin p ↦ coordAct j h)
            (coordAct_pairwise h _) w) =
        TensorProduct.map LinearMap.id
          (S.noncommProd (fun j : Rest ↦ dCoordAct (fun _ : Rest ↦ n) j h)
            (dCoordAct_pairwise' _ _ S))
          (split0Equiv K p hp n w) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro w
      rw [Finset.map_empty, Finset.noncommProd_empty, Finset.noncommProd_empty,
        Module.End.one_apply]
      change _ = TensorProduct.map LinearMap.id LinearMap.id _
      rw [TensorProduct.map_id]; rfl
    | cons j S hj ih =>
      intro w
      have h1 : ((Finset.cons j S hj).map emb).noncommProd (fun l : Fin p ↦ coordAct l h)
            (coordAct_pairwise h _) =
          coordAct j.1 h * (S.map emb).noncommProd (fun l : Fin p ↦ coordAct l h)
            (coordAct_pairwise h _) := by
        rw [Finset.map_cons, Finset.noncommProd_cons]; rfl
      have h2 : (Finset.cons j S hj).noncommProd
            (fun l : Rest ↦ dCoordAct (fun _ : Rest ↦ n) l h) (dCoordAct_pairwise' _ _ _) =
          dCoordAct (fun _ : Rest ↦ n) j h *
            S.noncommProd (fun l : Rest ↦ dCoordAct (fun _ : Rest ↦ n) l h)
              (dCoordAct_pairwise' _ _ S) :=
        Finset.noncommProd_cons _ _ _ _ _
      rw [h1, h2, Module.End.mul_apply, hstep_rest j, ih]
      change (TensorProduct.map (LinearMap.id : Module.End K (Fin n → K)) _).comp
          (TensorProduct.map LinearMap.id _) _ = _
      rw [← TensorProduct.map_comp, LinearMap.id_comp]; rfl
  have huniv_eq : (Finset.univ : Finset (Fin p)) =
      Finset.cons ⟨0, hp⟩ ((Finset.univ : Finset Rest).map emb)
        (by
          simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb,
            Function.Embedding.coeFn_mk]
          exact fun x ↦ x.2) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, true_and, true_iff, emb,
      Function.Embedding.coeFn_mk]
    by_cases hj : j = ⟨0, hp⟩
    · left; exact hj
    · right; exact ⟨⟨j, hj⟩, rfl⟩
  have hsplit : Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h)
        (coordAct_pairwise h Finset.univ) =
      coordAct ⟨0, hp⟩ h *
        ((Finset.univ : Finset Rest).map emb).noncommProd (fun j : Fin p ↦ coordAct j h)
          (coordAct_pairwise h _) := by
    conv_lhs => rw [huniv_eq]
    rw [Finset.noncommProd_cons]
  rw [hsplit, Module.End.mul_apply, split0Equiv_coordAct_zero, hrest_prod]
  change (TensorProduct.map h (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp
      (TensorProduct.map (LinearMap.id : Module.End K (Fin n → K)) _) _ = _
  rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- Helper: transporting `bottomLayerHom = 0` across a `LinearEquiv`. -/
private lemma bottomLayerHom_eq_zero_of_equiv {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : ∀ v, xM (DM v) = DM (xM v)) (hN : ∀ v, xN (DN v) = DN (xN v))
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (k : ℕ)
    (hzero : bottomLayerHom DN DN xN hN k = 0) :
    bottomLayerHom DM DM xM hM k = 0 := by
  have heD' : ∀ y, e.symm (DN y) = DM (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, heD, e.apply_symm_apply])
  have hcomp : bottomLayerHom DM DM xM hM k =
      (bottomLayerHom DN DM e.symm.toLinearMap heD' k).comp
        ((bottomLayerHom DN DN xN hN k).comp (bottomLayerHom DM DN e.toLinearMap heD k)) := by
    rw [bottomLayerHom_comp, bottomLayerHom_comp]
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ, LinearEquiv.coe_coe]
    congr 1
    apply Subtype.ext
    change xM v.1 = e.symm (xN (e v.1))
    rw [← hex, e.symm_apply_apply]
  rw [hcomp, hzero, LinearMap.zero_comp, LinearMap.comp_zero]

/-- **Coordinate-`0` `lemmaZ` Bridge**: if `h₀ ^ p = 1`, `X = ∏_j coordAct j h₀ - 1`, and
`φ : Module.End K (Fin n → K)` factors as `ψ₁ ∘ θ ∘ ψ₂` where `θ` is `j2Proj`, `j2Incl`, or
`shift K 2` intertwining `h₀` with `J_2`/`J_1`, then `F_k(coordAct 0 φ) = 0` for `1 ≤ k ≤ p - 1`. -/
private lemma bottomLayerHom_coordAct_zero_eq_zero_of_j2Incl (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} {h₀ : Module.End K (Fin n → K)} (hh₀ : h₀ ^ p = 1)
    (emb : (Fin 2 → K) →ₗ[K] (Fin n → K)) (hemb : ∀ x, emb (jordanBlock K 2 x) = h₀ (emb x))
    (proj : (Fin n → K) →ₗ[K] (Fin 1 → K)) (hproj : ∀ x, proj (h₀ x) = jordanBlock K 1 (proj x))
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    let hp : p.Prime := Fact.out
    let X : Module.End K ((Fin p → Fin n) → K) :=
      Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
        (coordAct_pairwise h₀ Finset.univ) - 1
    let φ : Module.End K (Fin n → K) := emb.comp ((j2Incl K).comp proj)
    have hcomm : ∀ v, coordAct ⟨0, hp.pos⟩ φ (X v) = X (coordAct ⟨0, hp.pos⟩ φ v) := fun v ↦ by
      have hφh : ∀ x, φ (h₀ x) = h₀ (φ x) := fun x ↦ by
        simp only [φ, LinearMap.comp_apply, hproj, j2Incl_intertwine, hemb]
      have hcomm0 : Commute (coordAct ⟨0, hp.pos⟩ φ)
          (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
            (coordAct_pairwise h₀ Finset.univ)) := by
        refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
        by_cases hj : j = ⟨0, hp.pos⟩
        · subst hj
          rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
          congr 1; exact LinearMap.ext hφh
        · exact coordAct_comm (Ne.symm hj) φ h₀
      have hcommX : Commute (coordAct ⟨0, hp.pos⟩ φ) X := hcomm0.sub_right (Commute.one_right _)
      simpa [Module.End.mul_apply] using LinearMap.congr_fun hcommX.eq v
    bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ φ) hcomm k = 0 := by
  intro hp X φ hcomm
  let Rest := {l : Fin p // l ≠ ⟨0, hp.pos⟩}
  let w : Module.End K ((Rest → Fin n) → K) :=
    Finset.univ.noncommProd (fun j : Rest ↦ dCoordAct (fun _ ↦ n) j h₀)
      (dCoordAct_pairwise' (fun _ ↦ n) (fun _ ↦ h₀) Finset.univ)
  have hw : w ^ p = 1 := by
    rw [noncommProd_pow]
    refine noncommProd_eq_one _ _ _ fun j _ ↦ ?_
    rw [← dCoordAct_pow, hh₀, dCoordAct_one]
  let D : Module.End K ((Fin n → K) ⊗[K] ((Rest → Fin n) → K)) := TensorProduct.map h₀ w - 1
  let D2 : Module.End K ((Fin 2 → K) ⊗[K] ((Rest → Fin n) → K)) :=
    TensorProduct.map (jordanBlock K 2) w - 1
  let D1 : Module.End K ((Fin 1 → K) ⊗[K] ((Rest → Fin n) → K)) :=
    TensorProduct.map (jordanBlock K 1) w - 1
  have hemb_int : ∀ x, TensorProduct.map emb (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D2 x) = D (TensorProduct.map emb LinearMap.id x) := fun x ↦ by
    have hcomp : (TensorProduct.map emb (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp
        (TensorProduct.map (jordanBlock K 2) w) =
        (TensorProduct.map h₀ w).comp (TensorProduct.map emb LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
        show emb.comp (jordanBlock K 2) = h₀.comp emb from LinearMap.ext hemb]
    simp only [D, D2, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]
  have hproj_int : ∀ x, TensorProduct.map proj (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D x) = D1 (TensorProduct.map proj LinearMap.id x) := fun x ↦ by
    have hcomp : (TensorProduct.map proj (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp
        (TensorProduct.map h₀ w) =
        (TensorProduct.map (jordanBlock K 1) w).comp (TensorProduct.map proj LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
        show proj.comp h₀ = (jordanBlock K 1).comp proj from LinearMap.ext hproj]
    simp only [D, D1, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]
  have hφ_int : ∀ x, TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D x) = D (TensorProduct.map φ LinearMap.id x) := fun x ↦ by
    have hfac : TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K)) =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Incl K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]
    rw [hfac, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hproj_int]
    change TensorProduct.map emb LinearMap.id
        (TensorProduct.map (j2Incl K) LinearMap.id
          ((TensorProduct.map (jordanBlock K 1) w - 1) (TensorProduct.map proj LinearMap.id x))) = _
    rw [j2Incl_tensor_intertwine]
    exact hemb_int _
  have hD_zero : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k = 0 := by
    have hfac : TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K)) =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Incl K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]
    have hZ := (lemmaZ p hw hk1 hkp).2.1
    have hcomp : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k =
        (bottomLayerHom D2 D (TensorProduct.map emb LinearMap.id) hemb_int k).comp
          ((bottomLayerHom D1 D2 (TensorProduct.map (j2Incl K) LinearMap.id)
              (j2Incl_tensor_intertwine w) k).comp
            (bottomLayerHom D D1 (TensorProduct.map proj LinearMap.id) hproj_int k)) := by
      rw [bottomLayerHom_comp, bottomLayerHom_comp]
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      congr 1; apply Subtype.ext
      change TensorProduct.map φ LinearMap.id v.1 =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Incl K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) v.1
      rw [hfac]
    rw [hcomp, hZ, LinearMap.zero_comp, LinearMap.comp_zero]
  have heD : ∀ v, split0Equiv K p hp.pos n (X v) = D (split0Equiv K p hp.pos n v) := fun v ↦ by
    simp only [X, D, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [split0Equiv_prod_coordAct]
  exact bottomLayerHom_eq_zero_of_equiv hcomm hφ_int (split0Equiv K p hp.pos n) heD
    (split0Equiv_coordAct_zero p hp.pos n φ) k hD_zero

private lemma bottomLayerHom_coordAct_zero_eq_zero_of_j2Proj (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} {h₀ : Module.End K (Fin n → K)} (hh₀ : h₀ ^ p = 1)
    (emb : (Fin 1 → K) →ₗ[K] (Fin n → K)) (hemb : ∀ x, emb (jordanBlock K 1 x) = h₀ (emb x))
    (proj : (Fin n → K) →ₗ[K] (Fin 2 → K)) (hproj : ∀ x, proj (h₀ x) = jordanBlock K 2 (proj x))
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    let hp : p.Prime := Fact.out
    let X : Module.End K ((Fin p → Fin n) → K) :=
      Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
        (coordAct_pairwise h₀ Finset.univ) - 1
    let φ : Module.End K (Fin n → K) := emb.comp ((j2Proj K).comp proj)
    have hcomm : ∀ v, coordAct ⟨0, hp.pos⟩ φ (X v) = X (coordAct ⟨0, hp.pos⟩ φ v) := fun v ↦ by
      have hφh : ∀ x, φ (h₀ x) = h₀ (φ x) := fun x ↦ by
        simp only [φ, LinearMap.comp_apply, hproj, j2Proj_intertwine, hemb]
      have hcomm0 : Commute (coordAct ⟨0, hp.pos⟩ φ)
          (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
            (coordAct_pairwise h₀ Finset.univ)) := by
        refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
        by_cases hj : j = ⟨0, hp.pos⟩
        · subst hj
          rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
          congr 1; exact LinearMap.ext hφh
        · exact coordAct_comm (Ne.symm hj) φ h₀
      have hcommX : Commute (coordAct ⟨0, hp.pos⟩ φ) X := hcomm0.sub_right (Commute.one_right _)
      simpa [Module.End.mul_apply] using LinearMap.congr_fun hcommX.eq v
    bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ φ) hcomm k = 0 := by
  intro hp X φ hcomm
  let Rest := {l : Fin p // l ≠ ⟨0, hp.pos⟩}
  let w : Module.End K ((Rest → Fin n) → K) :=
    Finset.univ.noncommProd (fun j : Rest ↦ dCoordAct (fun _ ↦ n) j h₀)
      (dCoordAct_pairwise' (fun _ ↦ n) (fun _ ↦ h₀) Finset.univ)
  have hw : w ^ p = 1 := by
    rw [noncommProd_pow]
    refine noncommProd_eq_one _ _ _ fun j _ ↦ ?_
    rw [← dCoordAct_pow, hh₀, dCoordAct_one]
  let D : Module.End K ((Fin n → K) ⊗[K] ((Rest → Fin n) → K)) := TensorProduct.map h₀ w - 1
  let D2 : Module.End K ((Fin 2 → K) ⊗[K] ((Rest → Fin n) → K)) :=
    TensorProduct.map (jordanBlock K 2) w - 1
  let D1 : Module.End K ((Fin 1 → K) ⊗[K] ((Rest → Fin n) → K)) :=
    TensorProduct.map (jordanBlock K 1) w - 1
  have hemb_int : ∀ x, TensorProduct.map emb (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D1 x) = D (TensorProduct.map emb LinearMap.id x) := fun x ↦ by
    have hcomp : (TensorProduct.map emb (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp
        (TensorProduct.map (jordanBlock K 1) w) =
        (TensorProduct.map h₀ w).comp (TensorProduct.map emb LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
        show emb.comp (jordanBlock K 1) = h₀.comp emb from LinearMap.ext hemb]
    simp only [D, D1, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]
  have hproj_int : ∀ x, TensorProduct.map proj (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D x) = D2 (TensorProduct.map proj LinearMap.id x) := fun x ↦ by
    have hcomp : (TensorProduct.map proj (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp
        (TensorProduct.map h₀ w) =
        (TensorProduct.map (jordanBlock K 2) w).comp (TensorProduct.map proj LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
        show proj.comp h₀ = (jordanBlock K 2).comp proj from LinearMap.ext hproj]
    simp only [D, D2, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]
  have hφ_int : ∀ x, TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K))
      (D x) = D (TensorProduct.map φ LinearMap.id x) := fun x ↦ by
    have hfac : TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K)) =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Proj K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]
    rw [hfac, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hproj_int]
    change TensorProduct.map emb LinearMap.id
        (TensorProduct.map (j2Proj K) LinearMap.id
          ((TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map proj LinearMap.id x))) = _
    rw [j2Proj_tensor_intertwine]
    exact hemb_int _
  have hD_zero : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k = 0 := by
    have hfac : TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K)) =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Proj K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]
    have hZ := (lemmaZ p hw hk1 hkp).1
    have hcomp : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k =
        (bottomLayerHom D1 D (TensorProduct.map emb LinearMap.id) hemb_int k).comp
          ((bottomLayerHom D2 D1 (TensorProduct.map (j2Proj K) LinearMap.id)
              (j2Proj_tensor_intertwine w) k).comp
            (bottomLayerHom D D2 (TensorProduct.map proj LinearMap.id) hproj_int k)) := by
      rw [bottomLayerHom_comp, bottomLayerHom_comp]
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      congr 1; apply Subtype.ext
      change TensorProduct.map φ LinearMap.id v.1 =
        (TensorProduct.map emb LinearMap.id).comp
          ((TensorProduct.map (j2Proj K) LinearMap.id).comp
            (TensorProduct.map proj LinearMap.id)) v.1
      rw [hfac]
    rw [hcomp, hZ, LinearMap.zero_comp, LinearMap.comp_zero]
  have heD : ∀ v, split0Equiv K p hp.pos n (X v) = D (split0Equiv K p hp.pos n v) := fun v ↦ by
    simp only [X, D, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [split0Equiv_prod_coordAct]
  exact bottomLayerHom_eq_zero_of_equiv hcomm hφ_int (split0Equiv K p hp.pos n) heD
    (split0Equiv_coordAct_zero p hp.pos n φ) k hD_zero

private lemma bottomLayerHom_coordAct_zero_shift2_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    let hp : p.Prime := Fact.out
    let X : Module.End K ((Fin p → Fin 2) → K) :=
      Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
        (coordAct_pairwise (jordanBlock K 2) Finset.univ) - 1
    have hcomm : ∀ v, coordAct ⟨0, hp.pos⟩ (shift K 2) (X v) =
        X (coordAct ⟨0, hp.pos⟩ (shift K 2) v) := fun v ↦ by
      have hcomm0 : Commute (coordAct ⟨0, hp.pos⟩ (shift K 2))
          (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
            (coordAct_pairwise (jordanBlock K 2) Finset.univ)) := by
        refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
        by_cases hj : j = ⟨0, hp.pos⟩
        · subst hj
          rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
          congr 1; simp [jordanBlock, mul_add, add_mul]
        · exact coordAct_comm (Ne.symm hj) (shift K 2) (jordanBlock K 2)
      have hcommX : Commute (coordAct ⟨0, hp.pos⟩ (shift K 2)) X :=
        hcomm0.sub_right (Commute.one_right _)
      simpa [Module.End.mul_apply] using LinearMap.congr_fun hcommX.eq v
    bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (shift K 2)) hcomm k = 0 := by
  intro hp X hcomm
  have hJ2p : jordanBlock K 2 ^ p = 1 := by
    have h := sub_one_pow_prime_pow p (jordanBlock K 2) 1
    rw [pow_one, jordanBlock_sub_one] at h
    have hsp : shift K 2 ^ p = 0 := by
      have h2 := hp.two_le
      rw [show p = 2 + (p - 2) by omega, pow_add, shift_pow_self, zero_mul]
    rw [hsp] at h
    exact sub_eq_zero.mp h.symm
  let Rest := {l : Fin p // l ≠ ⟨0, hp.pos⟩}
  let w : Module.End K ((Rest → Fin 2) → K) :=
    Finset.univ.noncommProd (fun j : Rest ↦ dCoordAct (fun _ ↦ 2) j (jordanBlock K 2))
      (dCoordAct_pairwise' (fun _ ↦ 2) (fun _ ↦ jordanBlock K 2) Finset.univ)
  have hw : w ^ p = 1 := by
    rw [noncommProd_pow]
    refine noncommProd_eq_one _ _ _ fun j _ ↦ ?_
    rw [← dCoordAct_pow, hJ2p, dCoordAct_one]
  let D : Module.End K ((Fin 2 → K) ⊗[K] ((Rest → Fin 2) → K)) :=
    TensorProduct.map (jordanBlock K 2) w - 1
  have heD : ∀ v, split0Equiv K p hp.pos 2 (X v) = D (split0Equiv K p hp.pos 2 v) := fun v ↦ by
    simp only [X, D, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [split0Equiv_prod_coordAct]
  exact bottomLayerHom_eq_zero_of_equiv hcomm (shift2_tensor_intertwine w)
    (split0Equiv K p hp.pos 2) heD (split0Equiv_coordAct_zero p hp.pos 2 (shift K 2)) k
    (lemmaZ p hw hk1 hkp).2.2

end CoordZeroLemmaZ

section TopLayer

variable {K : Type*} [Field K]

/-- General finite-difference identity in any commutative ring:
`∑_{m=0}^n (-1)^(n - m) C(n, m) (m + a)^k = 0` for `k < n`, and `= n!` for `k = n`. -/
private lemma alternating_choose_pow_sum {R : Type*} [CommRing R] :
    ∀ (n k : ℕ) (a : R),
      ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (m + a) ^ k =
        if k < n then 0 else if k = n then (Nat.factorial n : R) else
          ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (m + a) ^ k := by
  intro n
  induction n with
  | zero =>
    intro k a
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | succ n ih =>
    intro k a
    by_cases hk : k ≤ n + 1
    · -- First rewrite the `n + 1` alternating sum as `Δ_a` of the `n` alternating sum:
      -- `∑_{m=0}^{n+1} (-1)^{n+1-m} C(n+1, m) f(m) = ∑_{m=0}^n (-1)^{n-m} C(n, m) (f(m+1) - f(m))`.
      have hdelta : ∀ (f : ℕ → R),
          ∑ m ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - m) * (Nat.choose (n + 1) m : R) * f m =
            ∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (f (m + 1) - f m) := fun f ↦ by
        rw [Finset.sum_range_succ']
        have h0 : (-1 : R) ^ (n + 1 - 0) * (Nat.choose (n + 1) 0 : R) * f 0 =
            -((-1 : R) ^ n * (Nat.choose n 0 : R) * f 0) := by
          rw [Nat.sub_zero, pow_succ]; simp
        have hsplit : ∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n + 1 - (m + 1)) * (Nat.choose (n + 1) (m + 1) : R) * f (m + 1) =
            (∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f (m + 1)) +
            ∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - m) * (Nat.choose n (m + 1) : R) * f (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
        have hshift : (∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - m) * (Nat.choose n (m + 1) : R) * f (m + 1)) +
            (-((-1 : R) ^ n * (Nat.choose n 0 : R) * f 0)) =
            -(∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f m) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          rw [Finset.sum_range_succ' (fun m ↦ (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f m)]
          simp only [Nat.sub_zero, neg_add]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmlt : m < n := Finset.mem_range.mp hm
          have hsub : n - m = (n - (m + 1)) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [h0, hsplit, add_assoc, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hdelta (fun m ↦ ((m : R) + a) ^ k)]
      -- Expand `((m + 1 : R) + a)^k - (m + a)^k = ∑_{j=0}^{k-1} C(k, j) (m + a)^j`.
      cases k with
      | zero =>
        simp
      | succ k =>
        have hdiff : ∀ m : ℕ, (((m + 1 : ℕ) : R) + a) ^ (k + 1) - ((m : R) + a) ^ (k + 1) =
            ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : R) * ((m : R) + a) ^ j := fun m ↦ by
          have h1 : (((m + 1 : ℕ) : R) + a) = ((m : R) + a) + 1 := by push_cast; ring
          rw [h1, add_pow, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        simp_rw [hdiff, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ j ∈ Finset.range (k + 1),
            ∑ m ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - m) * (Nat.choose n m : R) *
                ((Nat.choose (k + 1) j : R) * ((m : R) + a) ^ j) =
              (Nat.choose (k + 1) j : R) *
                if j < n then 0 else if j = n then (Nat.factorial n : R) else
                  ∑ m ∈ Finset.range (n + 1),
                    (-1 : R) ^ (n - m) * (Nat.choose n m : R) * ((m : R) + a) ^ j := by
          intro j _
          rw [← ih j a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [Finset.sum_congr rfl hinner]
        by_cases hlt : k + 1 < n + 1
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjlt : j < n := by have := Finset.mem_range.mp hj; omega
          simp [hjlt]
        · have hkeq : k = n := by omega
          rw [hkeq]
          simp only [lt_self_iff_false, ↓reduceIte]
          rw [Finset.sum_range_succ,
            Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.mp hj], zero_add]
          simp only [lt_self_iff_false, ↓reduceIte, Nat.choose_succ_self_right, Nat.factorial_succ,
            Nat.cast_mul]
    · have h1 : ¬ k < n + 1 := by omega
      have h2 : k ≠ n + 1 := by omega
      simp [h1, h2]

private lemma alternating_choose_pow_sum_lt {R : Type*} [CommRing R] {n k : ℕ} (hk : k < n) :
    ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (m : R) ^ k = 0 := by
  have h := alternating_choose_pow_sum (R := R) n k 0
  simp only [add_zero, hk, ↓reduceIte] at h
  exact h

private lemma alternating_choose_pow_sum_eq {R : Type*} [CommRing R] (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (m : R) ^ n =
      (Nat.factorial n : R) := by
  have h := alternating_choose_pow_sum (R := R) n n 0
  simp only [add_zero, lt_self_iff_false, ↓reduceIte] at h
  exact h

/-- For odd prime `p` and `CharP K p`, the `(p - 1)`-th finite difference of `m ^ p` vanishes
because `(m : K) ^ p = (m : K)` by Fermat's Little Theorem and `1 < p - 1`. -/
private lemma alternating_choose_pow_sum_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∑ m ∈ Finset.range p,
      (-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hfermat : ∀ m : ℕ, (m : K) ^ p = (m : K) := fun m ↦ by
    induction m with
    | zero => rw [Nat.cast_zero, zero_pow hp.ne_zero]
    | succ m ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  have hr : ∑ m ∈ Finset.range p,
      (-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ p =
      ∑ m ∈ Finset.range ((p - 1) + 1),
        (-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ 1 := by
    rw [Nat.sub_add_cancel hp.one_le]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hfermat m, pow_one]
  rw [hr]
  exact alternating_choose_pow_sum_lt (R := K) (n := p - 1) (k := 1) (by omega)

/-- Product of `1 + z j` expanded over subsets when `z j` pairwise commute. -/
private lemma noncommProd_one_add {α R : Type*} [Ring R]
    (S : Finset α) (z : α → R)
    (hcomm : ∀ a b : α, a ≠ b → Commute (z a) (z b)) :
    S.noncommProd (fun j ↦ 1 + z j)
        (fun a _ b _ hne ↦ ((Commute.one_left _).add_left
          ((Commute.one_right _).add_right (hcomm a b hne)))) =
      ∑ T ∈ S.powerset, T.noncommProd z (fun a _ b _ hne ↦ hcomm a b hne) := by
  classical
  have hpw : ∀ (U : Finset α), (U : Set α).Pairwise (Function.onFun Commute z) :=
    fun _ a _ b _ hne ↦ hcomm a b hne
  have hpw1 : ∀ (U : Finset α),
      (U : Set α).Pairwise (Function.onFun Commute fun j ↦ 1 + z j) :=
    fun _ a _ b _ hne ↦
      (Commute.one_left _).add_left ((Commute.one_right _).add_right (hcomm a b hne))
  induction S using Finset.cons_induction with
  | empty =>
    have hL : (∅ : Finset α).noncommProd (fun j ↦ 1 + z j) (hpw1 ∅) = 1 :=
      Finset.noncommProd_empty _ _
    have hR : (∅ : Finset α).noncommProd z (hpw ∅) = 1 := Finset.noncommProd_empty _ _
    rw [Finset.powerset_empty, Finset.sum_singleton]
    exact hL.trans hR.symm
  | cons a S ha ih =>
    have h1 : (Finset.cons a S ha).noncommProd (fun j ↦ 1 + z j) (hpw1 _) =
        (1 + z a) * S.noncommProd (fun j ↦ 1 + z j) (hpw1 S) :=
      Finset.noncommProd_cons _ _ _ _ _
    rw [h1, ih, add_mul, one_mul, Finset.mul_sum]
    rw [Finset.cons_eq_insert, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      have himg : ∑ U ∈ S.powerset.image (insert a), U.noncommProd z (hpw U) =
          ∑ T ∈ S.powerset, (insert a T).noncommProd z (hpw _) := by
        refine Finset.sum_image fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_
        have ha1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U ↦ U.erase a) hEq
        rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
      rw [himg]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
      have hc : (Finset.cons a T haT).noncommProd z (hpw _) = z a * T.noncommProd z (hpw T) :=
        Finset.noncommProd_cons _ _ _ _ _
      rw [← Finset.cons_eq_insert a T haT]; exact hc.symm
    · rw [Finset.disjoint_left]
      intro U hU hU'
      rw [Finset.mem_image] at hU'
      rcases hU' with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))

/-- Helper: any unipotent endomorphism `f` on a finite-dimensional space `V` with
`finrank K (ker (f - 1)) = 1` is conjugate to `jordanBlock K (finrank K V)`. -/
private lemma exists_equiv_jordanBlock_of_finrank_ker_eq_one {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (hf : IsUnipotent f) (hker : finrank K (LinearMap.ker (f - 1)) = 1) :
    ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K),
      ∀ v, e (f v) = jordanBlock K (finrank K V) (e v) := by
  obtain ⟨r, dims, e, hpos, he, _⟩ := exists_piMap_jordanBlock hf
  have hr1 : r = 1 := by
    have h1 : finrank K (LinearMap.ker (f - 1)) =
        finrank K (LinearMap.ker (LinearMap.piMap (fun j : Fin r ↦ jordanBlock K (dims j)) - 1)) :=
      LinearEquiv.finrank_eq
        { toFun := fun v ↦ ⟨e v.1, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← he, ← map_sub]
            have hv := LinearMap.mem_ker.mp v.2
            rw [LinearMap.sub_apply, Module.End.one_apply] at hv
            rw [hv, map_zero]⟩
          invFun := fun w ↦ ⟨e.symm w.1, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
            apply e.injective
            rw [map_sub, he, e.apply_symm_apply, map_zero]
            have hw := LinearMap.mem_ker.mp w.2
            rw [LinearMap.sub_apply, Module.End.one_apply] at hw
            exact hw⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
          left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
          right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
    have h2 : finrank K (LinearMap.ker
        (LinearMap.piMap (fun j : Fin r ↦ jordanBlock K (dims j)) - 1)) = r := by
      let ek : LinearMap.ker (LinearMap.piMap (fun j : Fin r ↦ jordanBlock K (dims j)) - 1) ≃ₗ[K]
          (Fin r → K) :=
        { toFun := fun v j ↦ v.1 j ⟨0, hpos j⟩
          invFun := fun c ↦ ⟨fun j i ↦ if i.1 = 0 then c j else 0, by
            rw [LinearMap.mem_ker]
            funext j i
            simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_piMap,
              Pi.map_apply, Pi.sub_apply, Pi.zero_apply, jordanBlock, LinearMap.add_apply,
              Pi.add_apply, shift, LinearMap.pi_apply]
            by_cases hlt : i.1 + 1 < dims j
            · simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, Nat.succ_ne_zero, ↓reduceIte,
                add_zero, sub_self]
            · simp only [hlt, ↓reduceDIte, LinearMap.zero_apply, add_zero, sub_self]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun v ↦ Subtype.ext (funext fun j ↦ funext fun i ↦ by
            have hv := LinearMap.mem_ker.mp v.2
            have hstep : ∀ k : Fin (dims j), k.1 ≠ 0 → v.1 j k = 0 := fun k hk ↦ by
              have h0 := congrFun (congrFun hv j) ⟨k.1 - 1, by omega⟩
              simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_piMap,
                Pi.map_apply, Pi.sub_apply, Pi.zero_apply, jordanBlock, LinearMap.add_apply,
                Pi.add_apply, shift, LinearMap.pi_apply] at h0
              have hlt : k.1 - 1 + 1 < dims j := by omega
              simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, add_sub_cancel_left] at h0
              have hfin : (⟨k.1 - 1 + 1, hlt⟩ : Fin (dims j)) = k := Fin.ext (by dsimp; omega)
              rwa [hfin] at h0
            by_cases hi0 : i.1 = 0
            · simp only [hi0, ↓reduceIte]
              exact congrArg (v.1 j) (Fin.ext hi0.symm)
            · simp only [hi0, ↓reduceIte]
              exact (hstep i hi0).symm)
          right_inv := fun c ↦ funext fun j ↦ by simp }
      rw [LinearEquiv.finrank_eq ek, Module.finrank_fin_fun]
    omega
  subst hr1
  have hdim : dims 0 = finrank K V := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Fin.sum_univ_one,
      Module.finrank_fin_fun]
  let e1 : (∀ j : Fin 1, Fin (dims j) → K) ≃ₗ[K] (Fin (finrank K V) → K) :=
    { toFun := fun w k ↦ w 0 ⟨k.1, hdim.symm ▸ k.2⟩
      invFun := fun w j k ↦ w ⟨k.1, by rw [← hdim]; exact Subsingleton.elim j 0 ▸ k.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ funext fun j ↦ funext fun k ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rfl
      right_inv := fun w ↦ funext fun k ↦ rfl }
  refine ⟨e.trans e1, fun v ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, he]
  funext k
  have hjb_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₁ → K) (a : Fin n₂),
      jordanBlock K n₁ w ⟨a.1, h.symm ▸ a.2⟩ =
        jordanBlock K n₂ (fun b ↦ w ⟨b.1, h.symm ▸ b.2⟩) a := by
    rintro n₁ _ rfl w a; rfl
  exact hjb_cast hdim (e v 0) k

/-- **Theorem T, Top Layer (§3.1)** (`results/half-spin-oddp-tx-proof.md` §3.1, `2d094b2`,
independently refereed in `results/half-spin-oddp-tx-referee.md` §4.1, `87c68b4`):
for odd prime `p`, `CharP K p`, and `q = p ^ i` (`i ≥ 1`), the `p`-th bottom layer of
`u = tenOp K p (jordanBlock K (q + 1))` with respect to `X = u ^ (p * q) - 1` is exact
`J_{p * q - p + 2}` (in fact equal on all `blockCount d`, not just mod `I_p`). -/
theorem theoremT_top_layer_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    let q := p ^ i
    let u := tenOp K p (jordanBlock K (q + 1))
    let X := u ^ (p * q) - 1
    blockCount (bottomLayerMap X u (commute_pow_sub_one u (p * q)) p) d =
      blockCount (jordanBlock K (p * q - p + 2)) d := by
  intro q u X
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq_ge : 3 ≤ q := le_trans hp3 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi)
  have hq_pos : 0 < q := by omega
  have hq1_pos : 0 < q + 1 := Nat.succ_pos q
  let σ := cycPerm p hp.pos
  -- 1. Nilpotency `(u - 1) ^ (p^2 * q) = 0` and `X ^ p = 0`.
  have hsh_pq : shift K (q + 1) ^ (p * q) = 0 := by
    have hle : q + 1 ≤ p * q := by nlinarith
    rw [show p * q = (q + 1) + (p * q - (q + 1)) by omega, pow_add, shift_pow_self, zero_mul]
  have hu_nil : (u - 1) ^ (p ^ 2 * q) = 0 := by
    have h1 := tenOp_inflation (K := K) p (k := i + 1) (h := jordanBlock K (q + 1)) (by
      rw [jordanBlock_sub_one, pow_succ']; exact hsh_pq)
    have hexp : p ^ (i + 1 + 1) = p ^ 2 * q := by
      dsimp [q]; rw [pow_succ', pow_succ', sq, mul_assoc]
    rwa [hexp] at h1
  have hX_eq_sub : X = (u - 1) ^ (p * q) := by
    have h := sub_one_pow_prime_pow p u (i + 1)
    rw [pow_succ'] at h
    exact h.symm
  have hXp : X ^ p = 0 := by
    rw [hX_eq_sub, ← pow_mul, show p * q * p = p ^ 2 * q by ring]
    exact hu_nil
  -- 2. Since `X ^ p = 0`, `BottomLayer X p ≃ₗ[K] LinearMap.range (X ^ (p - 1))`.
  have hnum_eq : layerNum X p = LinearMap.range (X ^ (p - 1)) := by
    dsimp [layerNum]
    rw [inf_eq_right]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.one_le, hXp,
      LinearMap.zero_apply]
  have hden_eq : layerDen X p = ⊥ := by
    ext v
    change v.1 ∈ LinearMap.ker X ⊓ LinearMap.range (X ^ p) ↔ v = 0
    rw [hXp, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot, ← Submodule.coe_eq_zero]
  have hrange_inv : ∀ v ∈ LinearMap.range (X ^ (p - 1)), u v ∈ LinearMap.range (X ^ (p - 1)) := by
    rintro _ ⟨w, rfl⟩
    have hcomm : Commute (X ^ (p - 1)) u := (commute_pow_sub_one u (p * q)).pow_left (p - 1)
    exact ⟨u w, by simpa [Module.End.mul_apply] using LinearMap.congr_fun hcomm.eq w⟩
  let eTop : BottomLayer X p ≃ₗ[K] LinearMap.range (X ^ (p - 1)) :=
    (Submodule.quotEquivOfEq _ _ hden_eq).trans
      ((Submodule.quotEquivOfEqBot _ rfl).trans (LinearEquiv.ofEq _ _ hnum_eq))
  have heTop_map : ∀ z, eTop (bottomLayerMap X u (commute_pow_sub_one u (p * q)) p z) =
      LinearMap.restrict u hrange_inv (eTop z) := fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | H v => rfl
  rw [blockCount_conj' _ _ eTop heTop_map d]
  -- 3. Express `X = (∏_j (1 + z_j)) - 1` where `z_j = coordAct j (shift K (q + 1) ^ q)`.
  let Nq : Module.End K (Fin (q + 1) → K) := shift K (q + 1) ^ q
  have hNq_sq : Nq ^ 2 = 0 := by
    dsimp [Nq]; rw [← pow_mul]
    have hle : q + 1 ≤ q * 2 := by omega
    rw [show q * 2 = (q + 1) + (q * 2 - (q + 1)) by omega, pow_add, shift_pow_self, zero_mul]
  have hJq : jordanBlock K (q + 1) ^ q = 1 + Nq := by
    have h := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
    rw [jordanBlock_sub_one] at h
    exact eq_add_of_sub_eq' h.symm
  let z (j : Fin p) : Module.End K ((Fin p → Fin (q + 1)) → K) := coordAct j Nq
  have hz_sq : ∀ j, z j ^ 2 = 0 := fun j ↦ by
    change coordAct j Nq ^ 2 = 0
    rw [← coordAct_pow, hNq_sq, coordAct_zero]
  have hz_comm_all : ∀ a b : Fin p, a ≠ b → Commute (z a) (z b) := fun a b hne ↦
    coordAct_comm hne Nq Nq
  have hz_pw : ∀ (S : Finset (Fin p)), (S : Set (Fin p)).Pairwise (Function.onFun Commute z) :=
    fun _ a _ b _ hne ↦ hz_comm_all a b hne
  have hupq : u ^ (p * q) = Finset.univ.noncommProd (fun j ↦ 1 + z j)
      (fun a _ b _ hne ↦ (Commute.one_left _).add_left
        ((Commute.one_right _).add_right (hz_comm_all a b hne))) := by
    rw [pow_mul, tenOp_pow_p]
    refine (noncommProd_pow _ _ _ _).trans (Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _)
    rw [← coordAct_pow, hJq, coordAct_add, coordAct_one]
  let Ep1 : Module.End K ((Fin p → Fin (q + 1)) → K) :=
    ∑ j : Fin p, (Finset.univ.erase j).noncommProd z (hz_pw _)
  have hX_pow_pred : X ^ (p - 1) = ((Nat.factorial (p - 1) : K)) • Ep1 := by
    have hupq_pow : ∀ m : ℕ, (u ^ (p * q)) ^ m =
        ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset,
          ((m : K) ^ S.card) • S.noncommProd z (hz_pw S) := fun m ↦ by
      have h1zm : ∀ j : Fin p, (1 + z j) ^ m = 1 + (m : K) • z j := fun j ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc,
            show z j * z j = z j ^ 2 from (sq _).symm, hz_sq j, smul_zero, add_zero, add_assoc]
          congr 1; rw [Nat.cast_succ, add_smul, one_smul]
      have hcomm_m : ∀ a b : Fin p, a ≠ b → Commute ((m : K) • z a) ((m : K) • z b) :=
        fun a b hne ↦ (hz_comm_all a b hne).smul_left _ |>.smul_right _
      have hstep1 : (u ^ (p * q)) ^ m =
          Finset.univ.noncommProd (fun j ↦ 1 + (m : K) • z j)
            (fun a _ b _ hne ↦ (Commute.one_left _).add_left
              ((Commute.one_right _).add_right (hcomm_m a b hne))) := by
        rw [hupq]
        refine (noncommProd_pow _ _ _ m).trans ?_
        exact Finset.noncommProd_congr rfl (fun j _ ↦ h1zm j) _
      rw [hstep1, noncommProd_one_add Finset.univ (fun j ↦ (m : K) • z j) hcomm_m]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hsmul : ∀ (T : Finset (Fin p)),
          T.noncommProd (fun j ↦ (m : K) • z j) (fun a _ b _ hne ↦ hcomm_m a b hne) =
            ((m : K) ^ T.card) • T.noncommProd z (hz_pw T) := by
        intro T
        induction T using Finset.cons_induction with
        | empty =>
          have h1 : (∅ : Finset (Fin p)).noncommProd (fun j ↦ (m : K) • z j)
              (fun a _ b _ hne ↦ hcomm_m a b hne) = 1 := Finset.noncommProd_empty _ _
          have h2 : (∅ : Finset (Fin p)).noncommProd z (hz_pw ∅) = 1 :=
            Finset.noncommProd_empty _ _
          rw [h1, h2, Finset.card_empty, pow_zero, one_smul]
        | cons a T ha ih =>
          have h1 : (Finset.cons a T ha).noncommProd (fun j ↦ (m : K) • z j)
                (fun x _ y _ hne ↦ hcomm_m x y hne) =
              ((m : K) • z a) * T.noncommProd (fun j ↦ (m : K) • z j)
                (fun x _ y _ hne ↦ hcomm_m x y hne) := Finset.noncommProd_cons _ _ _ _ _
          have h2 : (Finset.cons a T ha).noncommProd z (hz_pw _) =
              z a * T.noncommProd z (hz_pw T) := Finset.noncommProd_cons _ _ _ _ _
          rw [h1, h2, ih, Finset.card_cons, pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul]
      exact hsmul S
    have hbin : X ^ (p - 1) =
        ∑ m ∈ Finset.range p,
          ((-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K)) • (u ^ (p * q)) ^ m := by
      have h1 : X = u ^ (p * q) + (-1) := sub_eq_add_neg _ _
      have hcm : Commute (u ^ (p * q)) (-1 : Module.End K ((Fin p → Fin (q + 1)) → K)) :=
        (Commute.one_right _).neg_right
      rw [h1, hcm.add_pow (p - 1), Nat.sub_add_cancel hp.one_le]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hneg1 : (-1 : Module.End K ((Fin p → Fin (q + 1)) → K)) ^ (p - 1 - m) =
          ((-1 : K) ^ (p - 1 - m)) • (1 : Module.End K _) := by
        rw [show (-1 : Module.End K _) = (-1 : K) • (1 : Module.End K _) by simp, smul_pow,
          one_pow]
      have hch : ((Nat.choose (p - 1) m : ℕ) : Module.End K ((Fin p → Fin (q + 1)) → K)) =
          (Nat.choose (p - 1) m : K) • (1 : Module.End K _) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      rw [hneg1, mul_smul_comm, mul_one, hch, mul_smul_comm, mul_one, smul_smul]
      congr 1; ring
    rw [hbin]
    simp_rw [hupq_pow, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcollect : ∀ S ∈ (Finset.univ : Finset (Fin p)).powerset,
        ∑ m ∈ Finset.range p,
          ((-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ S.card) •
            S.noncommProd z (hz_pw S) =
          (if S.card = p - 1 then (Nat.factorial (p - 1) : K) else 0) •
            S.noncommProd z (hz_pw S) := by
      intro S _
      rw [← Finset.sum_smul]
      congr 1
      have hcard_le : S.card ≤ p := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      by_cases hlt : S.card < p - 1
      · simp only [show S.card ≠ p - 1 by omega, ↓reduceIte]
        have hsum := alternating_choose_pow_sum_lt (R := K) hlt
        rwa [Nat.sub_add_cancel hp.one_le] at hsum
      · by_cases heq : S.card = p - 1
        · simp only [heq, ↓reduceIte]
          have hsum := alternating_choose_pow_sum_eq (R := K) (p - 1)
          rwa [Nat.sub_add_cancel hp.one_le] at hsum
        · have hcardp : S.card = p := by omega
          simp only [heq, ↓reduceIte]
          rw [hcardp]
          exact alternating_choose_pow_sum_prime p hp_odd
    rw [Finset.sum_congr rfl hcollect]
    let img : Finset (Finset (Fin p)) := Finset.univ.image (fun j : Fin p ↦ Finset.univ.erase j)
    have hsub : img ⊆ (Finset.univ : Finset (Fin p)).powerset := fun S _ ↦
      Finset.mem_powerset.mpr (Finset.subset_univ S)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image, Finset.smul_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcard : (Finset.univ.erase j).card = p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        simp only [hcard, ↓reduceIte]
      · intro j₁ _ j₂ _ hEq
        dsimp only at hEq
        by_contra hne
        have hmem : j₂ ∈ Finset.univ.erase j₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
        rw [hEq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
    · intro S _ hSnot
      have hne : S.card ≠ p - 1 := by
        intro hcard
        have hcomp : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
          omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp
        have hSeq : S = Finset.univ.erase j := by
          ext a
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro haS hEq
            subst hEq
            have : a ∈ Finset.univ \ S := by rw [hj]; exact Finset.mem_singleton_self a
            exact (Finset.mem_sdiff.mp this).2 haS
          · intro hne_j
            by_contra haS
            have : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩
            rw [hj, Finset.mem_singleton] at this
            exact hne_j this
        exact hSnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hSeq.symm⟩)
      simp only [hne, ↓reduceIte, zero_smul]
  -- 4. Entrywise formula for `S.noncommProd z _`.
  have hNq_apply : ∀ (y x : Fin (q + 1)),
      Nq (Pi.single y (1 : K)) x = if x.1 = 0 ∧ y.1 = q then 1 else 0 := fun y x ↦ by
    dsimp [Nq]; rw [shift_pow_apply]
    by_cases hlt : x.1 + q < q + 1
    · have hx0 : x.1 = 0 := by omega
      simp only [hlt, ↓reduceDIte]
      simp only [hx0, true_and]
      rw [Pi.single_apply]
      have hiff : (⟨0 + q, by omega⟩ : Fin (q + 1)) = y ↔ y.1 = q := by
        rw [Fin.ext_iff]; dsimp; omega
      simp only [hiff]
    · have hx0 : x.1 ≠ 0 := by omega
      simp only [hlt, ↓reduceDIte, hx0, false_and, ↓reduceIte]
  have hprod_z_apply : ∀ (S : Finset (Fin p)) (w : (Fin p → Fin (q + 1)) → K)
      (β : Fin p → Fin (q + 1)),
      S.noncommProd z (hz_pw S) w β =
        if ∀ l ∈ S, (β l).1 = 0 then
          w (fun l ↦ if l ∈ S then ⟨q, by omega⟩ else β l)
        else 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro w β
      have h1 : (∅ : Finset (Fin p)).noncommProd z (hz_pw ∅) = 1 := Finset.noncommProd_empty _ _
      rw [h1]; simp
    | cons a S ha ih =>
      intro w β
      have hc : (Finset.cons a S ha).noncommProd z (hz_pw _) =
          z a * S.noncommProd z (hz_pw S) := Finset.noncommProd_cons _ _ _ _ _
      rw [hc, Module.End.mul_apply]
      dsimp only [z, coordAct, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ y : Fin (q + 1),
          Nq (Pi.single y 1) (β a) *
              S.noncommProd z (hz_pw S) w (Function.update β a y) =
            if (β a).1 = 0 ∧ y.1 = q then
              S.noncommProd z (hz_pw S) w (Function.update β a y)
            else 0 := fun y ↦ by
        rw [hNq_apply]; split_ifs <;> simp
      change (∑ y, Nq (Pi.single y 1) (β a) *
        S.noncommProd z (hz_pw S) w (Function.update β a y)) = _
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      by_cases hβa : (β a).1 = 0
      · rw [Finset.sum_eq_single ⟨q, by omega⟩]
        · simp only [hβa, true_and, ↓reduceIte, ih]
          have hiff : (∀ l ∈ S, (Function.update β a ⟨q, by omega⟩ l).1 = 0) ↔
              ∀ l ∈ Finset.cons a S ha, (β l).1 = 0 := by
            constructor
            · intro h l hl
              rcases Finset.mem_cons.mp hl with rfl | hlS
              · exact hβa
              · have := h l hlS
                have hne : l ≠ a := fun heq ↦ by rw [heq] at hlS; exact ha hlS
                rwa [Function.update_of_ne hne] at this
            · intro h l hlS
              have hne : l ≠ a := fun heq ↦ by rw [heq] at hlS; exact ha hlS
              rw [Function.update_of_ne hne]
              exact h l (Finset.mem_cons_of_mem hlS)
          by_cases hcond : ∀ l ∈ S, (Function.update β a ⟨q, by omega⟩ l).1 = 0
          · simp only [eq_true hcond, eq_true (hiff.mp hcond), ↓reduceIte]
            congr 1; funext l
            by_cases hla : l = a
            · subst hla; simp [ha]
            · by_cases hlS : l ∈ S
              · simp [hlS]
              · simp [hlS, hla]
          · simp only [eq_false hcond, eq_false (mt hiff.mpr hcond), ↓reduceIte]
        · intro y _ hy
          have hyn : y.1 ≠ q := fun h ↦ hy (Fin.ext h)
          simp [hyn]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hnot : ¬ (∀ l ∈ Finset.cons a S ha, (β l).1 = 0) :=
          fun h ↦ hβa (h a (Finset.mem_cons_self a S))
        simp only [eq_false hnot, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ by simp [hβa]
  -- 5. Define ambient `(p * q + 1)`-dim subspace `M'` and characterize `range (X ^ (p - 1))`.
  let M' : Submodule K ((Fin p → Fin (q + 1)) → K) :=
    { carrier := {v | ∀ β : Fin p → Fin (q + 1), ∀ j₁ j₂ : Fin p,
        j₁ ≠ j₂ → (β j₁).1 ≠ 0 → (β j₂).1 ≠ 0 → v β = 0}
      add_mem' := fun hv hw β j₁ j₂ hne h1 h2 ↦ by
        simp [hv β j₁ j₂ hne h1 h2, hw β j₁ j₂ hne h1 h2]
      zero_mem' := fun _ _ _ _ _ _ ↦ rfl
      smul_mem' := fun c _ hv β j₁ j₂ hne h1 h2 ↦ by
        simp [hv β j₁ j₂ hne h1 h2] }
  let z0 : Fin (q + 1) := ⟨0, hq1_pos⟩
  let zq : Fin (q + 1) := ⟨q, by omega⟩
  let Rsub : Submodule K ((Fin p → Fin (q + 1)) → K) :=
    { carrier := {v | v ∈ M' ∧ ∀ j : Fin p,
        v (Function.update (fun _ ↦ z0) j zq) = v (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq)}
      add_mem' := fun hv hw ↦ ⟨M'.add_mem hv.1 hw.1, fun j ↦ by simp [hv.2 j, hw.2 j]⟩
      zero_mem' := ⟨M'.zero_mem, fun _ ↦ rfl⟩
      smul_mem' := fun c _ hv ↦ ⟨M'.smul_mem c hv.1, fun j ↦ by simp [hv.2 j]⟩ }
  have hfact_ne : ((Nat.factorial (p - 1) : K)) ≠ 0 := by
    intro h0
    have hdvd : p ∣ Nat.factorial (p - 1) := (CharP.cast_eq_zero_iff K p _).mp h0
    have hndvd : ∀ m < p, ¬ p ∣ Nat.factorial m := by
      intro m; induction m with
      | zero => intro _; exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt
      | succ m ih =>
        intro hm h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm h1
        · exact ih (by omega) h2
    exact hndvd (p - 1) (Nat.sub_lt hp.pos Nat.one_pos) hdvd
  have hrange_eq_Rsub : LinearMap.range (X ^ (p - 1)) = Rsub := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      rw [hX_pow_pred, LinearMap.smul_apply]
      refine Rsub.smul_mem _ ⟨?_, ?_⟩
      · intro β j₁ j₂ hne h1 h2
        simp only [Ep1, LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hprod_z_apply]
        have hnot : ¬ (∀ l ∈ Finset.univ.erase j, (β l).1 = 0) := by
          intro hall
          by_cases hj1 : j₁ = j
          · exact h2 (hall j₂ (Finset.mem_erase.mpr ⟨hj1 ▸ hne.symm, Finset.mem_univ _⟩))
          · exact h1 (hall j₁ (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩))
        simp only [eq_false hnot, ↓reduceIte]
      · intro j
        have heval_q : ∀ k : Fin p,
            Ep1 w (Function.update (fun _ ↦ z0) k zq) = w (fun _ ↦ zq) := fun k ↦ by
          simp only [Ep1, LinearMap.coe_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single k]
          · rw [hprod_z_apply]
            have hall : ∀ l ∈ Finset.univ.erase k,
                (Function.update (fun _ ↦ z0) k zq l).1 = 0 := fun l hl ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
            simp only [eq_true hall, ↓reduceIte]
            congr 1; funext l
            by_cases hlk : l = k
            · subst hlk; simp
            · simp [Finset.mem_erase, hlk, zq]
          · intro l _ hlk
            rw [hprod_z_apply]
            have hnot : ¬ (∀ m ∈ Finset.univ.erase l,
                (Function.update (fun _ ↦ z0) k zq m).1 = 0) := fun hall ↦ by
              have := hall k (Finset.mem_erase.mpr ⟨Ne.symm hlk, Finset.mem_univ _⟩)
              rw [Function.update_self] at this
              exact Nat.ne_of_gt hq_pos this
            simp only [eq_false hnot, ↓reduceIte]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [heval_q j, heval_q ⟨0, hp.pos⟩]
    · intro hv
      let w : (Fin p → Fin (q + 1)) → K := fun α ↦
        if α = fun _ ↦ zq then v (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq)
        else if h : ∃ j : Fin p, ∀ l : Fin p, l ≠ j → α l = zq then
          let j := Classical.choose h
          if (α j).1 = 0 then (if j = ⟨0, hp.pos⟩ then v (fun _ ↦ z0) else 0)
          else v (Function.update (fun _ ↦ z0) j (α j))
        else 0
      refine ⟨((Nat.factorial (p - 1) : K))⁻¹ • w, ?_⟩
      rw [hX_pow_pred, LinearMap.smul_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hfact_ne, one_smul]
      funext β
      simp only [Ep1, LinearMap.coe_sum, Finset.sum_apply]
      by_cases hzero : ∀ l : Fin p, (β l).1 = 0
      · have hβ0 : β = fun _ ↦ z0 := funext fun l ↦ Fin.ext (hzero l)
        rw [hβ0]
        rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
        · rw [hprod_z_apply]
          have hall : ∀ l ∈ Finset.univ.erase (⟨0, hp.pos⟩ : Fin p), (z0 : Fin (q + 1)).1 = 0 :=
            fun _ _ ↦ rfl
          simp only [eq_true hall, ↓reduceIte]
          let α₀ : Fin p → Fin (q + 1) := fun l ↦
            if l ∈ Finset.univ.erase ⟨0, hp.pos⟩ then zq else z0
          have hne_q : α₀ ≠ fun _ ↦ zq := fun h ↦ by
            have := congrArg Fin.val (congrFun h ⟨0, hp.pos⟩)
            simp [α₀, z0, zq] at this; omega
          have hex : ∃ j : Fin p, ∀ l : Fin p, l ≠ j → α₀ l = zq :=
            ⟨⟨0, hp.pos⟩, fun l hl ↦ by
              simp only [α₀, Finset.mem_erase, Finset.mem_univ, and_true]
              simp only [eq_true hl, ↓reduceIte]⟩
          have hj_eq : Classical.choose hex = ⟨0, hp.pos⟩ := by
            by_contra hne
            have := Classical.choose_spec hex ⟨0, hp.pos⟩ (Ne.symm hne)
            have hval := congrArg Fin.val this
            simp [α₀, z0, zq] at hval; omega
          change w α₀ = v (fun _ ↦ z0)
          simp only [w, hne_q, ↓reduceIte, eq_true hex, ↓reduceDIte, hj_eq]
          have hα0 : (α₀ ⟨0, hp.pos⟩).1 = 0 := by simp [α₀, z0]
          simp only [hα0, ↓reduceIte]
        · intro j _ hj0
          rw [hprod_z_apply]
          have hall : ∀ l ∈ Finset.univ.erase j, (z0 : Fin (q + 1)).1 = 0 := fun _ _ ↦ rfl
          simp only [eq_true hall, ↓reduceIte]
          let αj : Fin p → Fin (q + 1) := fun l ↦ if l ∈ Finset.univ.erase j then zq else z0
          have hne_q : αj ≠ fun _ ↦ zq := fun h ↦ by
            have := congrArg Fin.val (congrFun h j)
            simp [αj, z0, zq] at this; omega
          have hex : ∃ k : Fin p, ∀ l : Fin p, l ≠ k → αj l = zq :=
            ⟨j, fun l hl ↦ by
              simp only [αj, Finset.mem_erase, Finset.mem_univ, and_true]
              simp only [eq_true hl, ↓reduceIte]⟩
          have hj_eq : Classical.choose hex = j := by
            by_contra hne
            have := Classical.choose_spec hex j (Ne.symm hne)
            have hval := congrArg Fin.val this
            simp [αj, z0, zq] at hval; omega
          change w αj = 0
          simp only [w, hne_q, ↓reduceIte, eq_true hex, ↓reduceDIte, hj_eq]
          have hαj : (αj j).1 = 0 := by simp [αj, z0]
          simp only [hαj, hj0, ↓reduceIte]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · push Not at hzero
        obtain ⟨j₀, hj₀⟩ := hzero
        by_cases hother : ∃ j₁ : Fin p, j₁ ≠ j₀ ∧ (β j₁).1 ≠ 0
        · obtain ⟨j₁, hj₁_ne, hj₁⟩ := hother
          rw [hv.1 β j₁ j₀ hj₁_ne hj₁ hj₀]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hprod_z_apply]
          have hnot : ¬ (∀ l ∈ Finset.univ.erase j, (β l).1 = 0) := fun hall ↦ by
            by_cases h : j₁ = j
            · exact hj₀ (hall j₀ (Finset.mem_erase.mpr ⟨h ▸ hj₁_ne.symm, Finset.mem_univ _⟩))
            · exact hj₁ (hall j₁ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
          simp only [eq_false hnot, ↓reduceIte]
        · push Not at hother
          have hβ_upd : β = Function.update (fun _ ↦ z0) j₀ (β j₀) := by
            funext l
            by_cases h : l = j₀
            · subst h; simp
            · rw [Function.update_of_ne h]; exact Fin.ext (hother l h)
          rw [Finset.sum_eq_single j₀]
          · rw [hprod_z_apply]
            have hall : ∀ l ∈ Finset.univ.erase j₀, (β l).1 = 0 := fun l hl ↦
              hother l (Finset.ne_of_mem_erase hl)
            simp only [eq_true hall, ↓reduceIte]
            let α₀ : Fin p → Fin (q + 1) := fun l ↦
              if l ∈ Finset.univ.erase j₀ then zq else β l
            change w α₀ = v β
            by_cases hqeq : β j₀ = zq
            · have hα_eq : α₀ = fun _ ↦ zq := funext fun l ↦ by
                by_cases h : l = j₀
                · subst h; simp [α₀, hqeq]
                · simp [α₀, Finset.mem_erase, h]
              simp only [w, hα_eq, ↓reduceIte]
              rw [hβ_upd, hqeq, hv.2 j₀]
            · have hne_q : α₀ ≠ fun _ ↦ zq := fun h ↦ hqeq (by
                have := congrFun h j₀; simpa [α₀] using this)
              have hex : ∃ k : Fin p, ∀ l : Fin p, l ≠ k → α₀ l = zq :=
                ⟨j₀, fun l hl ↦ by simp [α₀, Finset.mem_erase, hl]⟩
              have hj_eq : Classical.choose hex = j₀ := by
                by_contra hne
                have := Classical.choose_spec hex j₀ (Ne.symm hne)
                exact hqeq (by simpa [α₀] using this)
              simp only [w, hne_q, ↓reduceIte, eq_true hex, ↓reduceDIte, hj_eq]
              have hαj0 : α₀ j₀ = β j₀ := by simp [α₀]
              rw [hαj0]
              simp only [hj₀, ↓reduceIte, ← hβ_upd]
          · intro j _ hjj0
            rw [hprod_z_apply]
            have hnot : ¬ (∀ l ∈ Finset.univ.erase j, (β l).1 = 0) := fun hall ↦
              hj₀ (hall j₀ (Finset.mem_erase.mpr ⟨Ne.symm hjj0, Finset.mem_univ _⟩))
            simp only [eq_false hnot, ↓reduceIte]
          · intro hm; exact absurd (Finset.mem_univ _) hm
  -- 6. Explicit formula for `u v β`, `u`-invariance of `M'`, and `finrank (ker (u|_{M'} - 1)) = 1`.
  have hu_apply : ∀ (v : (Fin p → Fin (q + 1)) → K) (β : Fin p → Fin (q + 1)),
      u v β = v (β ∘ σ) +
        if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then
          v (Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ ∘ σ)
        else 0 := fun v β ↦ by
    dsimp only [u, tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hjb : ∀ y : Fin (q + 1),
        jordanBlock K (q + 1) (Pi.single y (1 : K)) (β ⟨0, hp.pos⟩) =
          (if β ⟨0, hp.pos⟩ = y then 1 else 0) +
          (if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then
            if (⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ : Fin (q + 1)) = y then 1 else 0
          else 0) := fun y ↦ by
      simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
        LinearMap.pi_apply]
      congr 1
      · rw [Pi.single_apply]
      · by_cases hlt : (β ⟨0, hp.pos⟩).1 + 1 < q + 1
        · simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, Pi.single_apply]
        · simp only [hlt, ↓reduceDIte, LinearMap.zero_apply]
    simp_rw [hjb, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (β ⟨0, hp.pos⟩)]
      · simp only [↓reduceIte, one_mul, Function.update_eq_self]; rfl
      · intro y _ hy; simp only [Ne.symm hy, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨(β ⟨0, hp.pos⟩).1 + 1, hlt⟩]
        · simp only [↓reduceIte, one_mul]; rfl
        · intro y _ hy; simp only [Ne.symm hy, ↓reduceIte, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · refine Finset.sum_eq_zero fun y _ ↦ by simp only [zero_mul]
  have hM'_inv : ∀ v ∈ M', u v ∈ M' := fun v hv β j₁ j₂ hne h1 h2 ↦ by
    rw [hu_apply]
    have ht1 : v (β ∘ σ) = 0 := hv (β ∘ σ) (σ.symm j₁) (σ.symm j₂)
      (fun h ↦ hne (σ.symm.injective h)) (by simpa using h1) (by simpa using h2)
    have ht2 : (if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then
          v (Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ ∘ σ) else 0) = 0 := by
      split_ifs with hlt
      · by_cases hj10 : j₁ = ⟨0, hp.pos⟩
        · subst hj10
          refine hv _ (σ.symm ⟨0, hp.pos⟩) (σ.symm j₂) (fun h ↦ hne (σ.symm.injective h)) ?_ ?_
          · simp
          · rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hne.symm]
            exact h2
        · refine hv _ (σ.symm ⟨0, hp.pos⟩) (σ.symm j₁)
            (fun h ↦ hj10 (σ.symm.injective h).symm) ?_ ?_
          · simp
          · rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj10]
            exact h1
      · rfl
    rw [ht1, ht2, add_zero]
  let uM' : Module.End K M' := LinearMap.restrict u hM'_inv
  have huM'_unip : IsUnipotent uM' := by
    refine ⟨p ^ 2 * q, ?_⟩
    have hpow : ∀ (k : ℕ) (v : M'), (((uM' - 1) ^ k) v).1 = ((u - 1) ^ k) v.1 := by
      intro k; induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change u ((((uM' - 1) ^ k) v).1) - (((uM' - 1) ^ k) v).1 = _
        rw [ih]; rfl
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [hpow, hu_nil]; rfl
  -- Show `finrank K (ker (uM' - 1)) = 1` (spanned by `Pi.single (const 0) 1`).
  have hker_M' : finrank K (LinearMap.ker (uM' - 1)) = 1 := by
    let e0v : (Fin p → Fin (q + 1)) → K := Pi.single (fun _ ↦ z0) (1 : K)
    have he0_mem : e0v ∈ M' := fun β j₁ j₂ _ h1 _ ↦ by
      have hne : β ≠ fun _ ↦ z0 := fun h ↦ h1 (by simp [h, z0])
      exact Pi.single_eq_of_ne hne _
    have he0_ker : (⟨e0v, he0_mem⟩ : M') ∈ LinearMap.ker (uM' - 1) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      change u e0v - e0v = 0
      rw [sub_eq_zero]; funext β
      rw [hu_apply]
      have ht2 : (if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then
            e0v (Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ ∘ σ) else 0) = 0 := by
        split_ifs with hlt
        · have hne : Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, hlt⟩ ∘ σ ≠
              fun _ ↦ z0 := fun h ↦ by
            have := congrArg Fin.val (congrFun h (σ.symm ⟨0, hp.pos⟩))
            simp [z0] at this
          exact Pi.single_eq_of_ne hne _
        · rfl
      rw [ht2, add_zero]
      have hiff : β ∘ σ = (fun _ ↦ z0) ↔ β = fun _ ↦ z0 := by
        constructor
        · intro h; funext j; have := congrFun h (σ.symm j); simpa using this
        · intro h; rw [h]; rfl
      dsimp only [e0v]; rw [Pi.single_apply, Pi.single_apply]; simp only [hiff]
    let ek : LinearMap.ker (uM' - 1) ≃ₗ[K] K :=
      { toFun := fun v ↦ v.1.1 (fun _ ↦ z0)
        invFun := fun c ↦ c • ⟨⟨e0v, he0_mem⟩, he0_ker⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          apply Subtype.ext; apply Subtype.ext; funext β
          have huv : u v.1.1 = v.1.1 := by
            have h := congrArg Subtype.val (LinearMap.mem_ker.mp v.2)
            exact sub_eq_zero.mp h
          have hconst : ∀ (r : Fin (q + 1)), r.1 ≠ 0 → ∀ (j : Fin p),
              v.1.1 (Function.update (fun _ ↦ z0) j r) =
                v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) := fun r hr ↦ by
            have hstep : ∀ j : Fin p, j ≠ ⟨0, hp.pos⟩ →
                v.1.1 (Function.update (fun _ ↦ z0) j r) =
                  v.1.1 (Function.update (fun _ ↦ z0) (σ.symm j) r) := fun j hj ↦ by
              have h1 := congrFun huv (Function.update (fun _ ↦ z0) j r)
              rw [hu_apply] at h1
              have h0val : (Function.update (fun _ ↦ z0) j r ⟨0, hp.pos⟩).1 = 0 := by
                rw [Function.update_of_ne (Ne.symm hj)]
              have hlt : (Function.update (fun _ ↦ z0) j r ⟨0, hp.pos⟩).1 + 1 < q + 1 := by omega
              simp only [hlt, ↓reduceDIte] at h1
              have ht2 : v.1.1 (Function.update (Function.update (fun _ ↦ z0) j r) ⟨0, hp.pos⟩
                    ⟨(Function.update (fun _ ↦ z0) j r ⟨0, hp.pos⟩).1 + 1, hlt⟩ ∘ σ) = 0 := by
                refine v.1.2 _ (σ.symm ⟨0, hp.pos⟩) (σ.symm j)
                  (fun h ↦ hj (σ.symm.injective h).symm) ?_ ?_
                · simp
                · rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj,
                    Function.update_self]
                  exact hr
              rw [ht2, add_zero] at h1
              have hcomp : Function.update (fun _ ↦ z0) j r ∘ σ =
                  Function.update (fun _ ↦ z0) (σ.symm j) r := by
                funext l
                by_cases hl : l = σ.symm j
                · subst hl; simp
                · have hσl : σ l ≠ j := fun h ↦ hl (by rw [← h]; simp)
                  rw [Function.comp_apply, Function.update_of_ne hσl, Function.update_of_ne hl]
              rw [hcomp] at h1
              exact h1.symm
            -- Walk backwards from any `j` to `0` by induction on `j.1`.
            have hind : ∀ (k : ℕ) (hk : k < p),
                v.1.1 (Function.update (fun _ ↦ z0) ⟨k, hk⟩ r) =
                  v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ih =>
                intro hkp
                have hne : (⟨k + 1, hkp⟩ : Fin p) ≠ ⟨0, hp.pos⟩ := by simp [Fin.ext_iff]
                rw [hstep ⟨k + 1, hkp⟩ hne]
                have hsymm : σ.symm ⟨k + 1, hkp⟩ = ⟨k, by omega⟩ := by
                  apply Fin.ext
                  change (k + 1 + p - 1) % p = k
                  rw [show k + 1 + p - 1 = k + p by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hsymm, ih (by omega)]
            intro j; exact hind j.1 j.2
          have hvanish : ∀ (r : Fin (q + 1)), r.1 ≠ 0 →
              v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) = 0 := fun r hr ↦ by
            have hprev_lt : r.1 - 1 + 1 < q + 1 := by have := r.2; omega
            have h1 := congrFun huv (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ ⟨r.1 - 1, by omega⟩)
            rw [hu_apply] at h1
            simp only [Function.update_self, hprev_lt, ↓reduceDIte, Function.update_idem] at h1
            have hfin_r : (⟨r.1 - 1 + 1, hprev_lt⟩ : Fin (q + 1)) = r := Fin.ext (by dsimp; omega)
            rw [hfin_r] at h1
            have hcomp1 : Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ ⟨r.1 - 1, by omega⟩ ∘ σ =
                Function.update (fun _ ↦ z0) (σ.symm ⟨0, hp.pos⟩) ⟨r.1 - 1, by omega⟩ := by
              funext l
              by_cases hl : l = σ.symm ⟨0, hp.pos⟩
              · subst hl; simp
              · have hσl : σ l ≠ ⟨0, hp.pos⟩ := fun h ↦ hl (by rw [← h]; simp)
                rw [Function.comp_apply, Function.update_of_ne hσl, Function.update_of_ne hl]
            have hcomp2 : Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r ∘ σ =
                Function.update (fun _ ↦ z0) (σ.symm ⟨0, hp.pos⟩) r := by
              funext l
              by_cases hl : l = σ.symm ⟨0, hp.pos⟩
              · subst hl; simp
              · have hσl : σ l ≠ ⟨0, hp.pos⟩ := fun h ↦ hl (by rw [← h]; simp)
                rw [Function.comp_apply, Function.update_of_ne hσl, Function.update_of_ne hl]
            rw [hcomp1, hcomp2] at h1
            have hsame : v.1.1 (Function.update (fun _ ↦ z0) (σ.symm ⟨0, hp.pos⟩)
                ⟨r.1 - 1, by omega⟩) =
                v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ ⟨r.1 - 1, by omega⟩) := by
              by_cases hr1 : r.1 - 1 = 0
              · have h0 : (⟨r.1 - 1, by omega⟩ : Fin (q + 1)) = z0 := Fin.ext hr1
                rw [h0]
                refine congrArg v.1.1 (funext fun l ↦ ?_)
                simp only [Function.update_apply, ite_self]
              · exact hconst ⟨r.1 - 1, by omega⟩ hr1 (σ.symm ⟨0, hp.pos⟩)
            rw [hsame, hconst r hr (σ.symm ⟨0, hp.pos⟩)] at h1
            exact add_left_cancel (h1.trans (add_zero _).symm)
          -- Now evaluate `v.1.1 β = (v.1.1 (const 0) • e0v) β`.
          change (v.1.1 (fun _ ↦ z0) • e0v) β = v.1.1 β
          by_cases hβ0 : β = fun _ ↦ z0
          · subst hβ0; simp [e0v]
          · simp only [Pi.smul_apply, smul_eq_mul, e0v, Pi.single_eq_of_ne hβ0, mul_zero]
            have hex : ∃ j : Fin p, (β j).1 ≠ 0 := by
              by_contra hall; push Not at hall
              exact hβ0 (funext fun j ↦ Fin.ext (hall j))
            obtain ⟨j₀, hj₀⟩ := hex
            by_cases h2 : ∃ j₁ : Fin p, j₁ ≠ j₀ ∧ (β j₁).1 ≠ 0
            · obtain ⟨j₁, hj₁_ne, hj₁⟩ := h2
              exact (v.1.2 β j₁ j₀ hj₁_ne hj₁ hj₀).symm
            · push Not at h2
              have hβ_eq : β = Function.update (fun _ ↦ z0) j₀ (β j₀) := by
                funext l
                by_cases h : l = j₀
                · subst h; simp
                · rw [Function.update_of_ne h]; exact Fin.ext (h2 l h)
              rw [hβ_eq, hconst (β j₀) hj₀ j₀, hvanish (β j₀) hj₀]
        right_inv := fun c ↦ by simp [e0v] }
    rw [LinearEquiv.finrank_eq ek, Module.finrank_self]
  -- 7. Compute `finrank K Rsub = p * q - p + 2` and apply `blockCount_restrict_jordanBlock`.
  have hdim_Rsub : finrank K Rsub = p * q - p + 2 := by
    let eR : Rsub ≃ₗ[K] (Unit ⊕ (Fin p × Fin (q - 1)) ⊕ Unit → K) :=
      { toFun := fun v x ↦ match x with
          | Sum.inl () => v.1 (fun _ ↦ z0)
          | Sum.inr (Sum.inl (j, r)) => v.1 (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩)
          | Sum.inr (Sum.inr ()) => v.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq)
        invFun := fun f ↦ ⟨fun β ↦
          if β = fun _ ↦ z0 then f (Sum.inl ())
          else if h : ∃ j : Fin p, ∀ l : Fin p, l ≠ j → (β l).1 = 0 then
            let j := Classical.choose h
            if hq : (β j).1 = q then f (Sum.inr (Sum.inr ()))
            else if h0 : (β j).1 = 0 then f (Sum.inl ())
            else f (Sum.inr (Sum.inl (j, ⟨(β j).1 - 1, by have := (β j).2; omega⟩)))
          else 0, by
          refine ⟨fun β j₁ j₂ hne h1 h2 ↦ ?_, fun j ↦ ?_⟩
          · have hβ0 : β ≠ fun _ ↦ z0 := fun h ↦ h1 (by simp [h, z0])
            have hnot : ¬ ∃ j : Fin p, ∀ l : Fin p, l ≠ j → (β l).1 = 0 := by
              rintro ⟨j, hj⟩
              by_cases h : j₁ = j
              · exact h2 (hj j₂ (h ▸ hne.symm))
              · exact h1 (hj j₁ h)
            simp only [hβ0, ↓reduceIte, eq_false hnot, ↓reduceDIte]
          · have heval : ∀ k : Fin p,
                (if Function.update (fun _ ↦ z0) k zq = fun _ ↦ z0 then f (Sum.inl ())
                 else if h : ∃ j : Fin p, ∀ l : Fin p, l ≠ j →
                     (Function.update (fun _ ↦ z0) k zq l).1 = 0 then
                   let j := Classical.choose h
                   if hq : (Function.update (fun _ ↦ z0) k zq j).1 = q then
                     f (Sum.inr (Sum.inr ()))
                   else if h0 : (Function.update (fun _ ↦ z0) k zq j).1 = 0 then f (Sum.inl ())
                   else f (Sum.inr (Sum.inl (j, ⟨(Function.update (fun _ ↦ z0) k zq j).1 - 1,
                     by have := (Function.update (fun _ ↦ z0) k zq j).2; omega⟩)))
                 else 0) = f (Sum.inr (Sum.inr ())) := fun k ↦ by
              have hne0 : Function.update (fun _ ↦ z0) k zq ≠ fun _ ↦ z0 := fun h ↦ by
                have := congrArg Fin.val (congrFun h k)
                simp [z0, zq] at this; omega
              have hex : ∃ j : Fin p, ∀ l : Fin p, l ≠ j →
                  (Function.update (fun _ ↦ z0) k zq l).1 = 0 :=
                ⟨k, fun l hl ↦ by rw [Function.update_of_ne hl]⟩
              have hjk : Classical.choose hex = k := by
                by_contra hne
                have := Classical.choose_spec hex k (Ne.symm hne)
                rw [Function.update_self] at this
                exact Nat.ne_of_gt hq_pos this
              simp only [hne0, ↓reduceIte, eq_true hex, ↓reduceDIte, hjk, Function.update_self,
                zq]
            dsimp only
            rw [heval j, heval ⟨0, hp.pos⟩]⟩
        map_add' := fun _ _ ↦ funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟨j, r⟩ | ⟨⟩⟩ <;> rfl
        map_smul' := fun _ _ ↦ funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟨j, r⟩ | ⟨⟩⟩ <;> rfl
        left_inv := fun v ↦ Subtype.ext (funext fun β ↦ by
          dsimp only
          by_cases hβ0 : β = fun _ ↦ z0
          · subst hβ0; simp
          · simp only [hβ0, ↓reduceIte]
            by_cases hex : ∃ j : Fin p, ∀ l : Fin p, l ≠ j → (β l).1 = 0
            · simp only [eq_true hex, ↓reduceDIte]
              split_ifs with hqeq h0eq
              · set j := Classical.choose hex
                have hj := Classical.choose_spec hex
                have hβ_upd : β = Function.update (fun _ ↦ z0) j (β j) := by
                  funext l
                  by_cases h : l = j
                  · subst h; simp
                  · rw [Function.update_of_ne h]; exact Fin.ext (hj l h)
                have hfin : β j = zq := Fin.ext hqeq
                rw [hβ_upd, hfin, v.2.2 j]
              · set j := Classical.choose hex
                have hj := Classical.choose_spec hex
                exfalso; apply hβ0; funext l
                by_cases h : l = j
                · subst h; exact Fin.ext h0eq
                · exact Fin.ext (hj l h)
              · set j := Classical.choose hex
                have hj := Classical.choose_spec hex
                refine congrArg v.1 (funext fun l ↦ ?_)
                by_cases h : l = j
                · subst h
                  change Function.update (fun _ ↦ z0) j ⟨(β j).1 - 1 + 1, _⟩ j = β j
                  rw [Function.update_self]; apply Fin.ext; dsimp; omega
                · change Function.update (fun _ ↦ z0) j ⟨(β j).1 - 1 + 1, _⟩ l = β l
                  rw [Function.update_of_ne h]; exact Fin.ext (hj l h).symm
            · simp only [eq_false hex, ↓reduceDIte]
              have hex1 : ∃ j₁ : Fin p, (β j₁).1 ≠ 0 := by
                by_contra hall; push Not at hall
                exact hβ0 (funext fun l ↦ Fin.ext (hall l))
              obtain ⟨j₁, hj₁⟩ := hex1
              have hex2 : ∃ j₂ : Fin p, j₂ ≠ j₁ ∧ (β j₂).1 ≠ 0 := by
                by_contra hall; push Not at hall
                exact hex ⟨j₁, hall⟩
              obtain ⟨j₂, hj₂_ne, hj₂⟩ := hex2
              exact (v.2.1 β j₂ j₁ hj₂_ne hj₂ hj₁).symm)
        right_inv := fun f ↦ funext fun x ↦ by
          rcases x with ⟨⟩ | ⟨⟨j, r⟩ | ⟨⟩⟩
          · simp
          · dsimp only
            have hne0 : Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩ ≠ fun _ ↦ z0 :=
              fun h ↦ by
                have := congrArg Fin.val (congrFun h j)
                simp [z0] at this
            have hex : ∃ k : Fin p, ∀ l : Fin p, l ≠ k →
                (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩ l).1 = 0 :=
              ⟨j, fun l hl ↦ by rw [Function.update_of_ne hl]⟩
            have hjk : Classical.choose hex = j := by
              by_contra hne
              have := Classical.choose_spec hex j (Ne.symm hne)
              simp at this
            have hneq : r.1 + 1 ≠ q := by have := r.2; omega
            have hne0' : r.1 + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, eq_true hex, ↓reduceDIte, hjk, Function.update_self,
              hneq, hne0']
            exact congrArg f (congrArg Sum.inr (congrArg Sum.inl
              (Prod.ext rfl (Fin.ext (Nat.add_sub_cancel r.1 1)))))
          · dsimp only
            have hne0 : Function.update (fun _ ↦ z0) (⟨0, hp.pos⟩ : Fin p) zq ≠ fun _ ↦ z0 :=
              fun h ↦ by
                have := congrArg Fin.val (congrFun h (⟨0, hp.pos⟩ : Fin p))
                simp [z0, zq] at this; omega
            have hex : ∃ k : Fin p, ∀ l : Fin p, l ≠ k →
                (Function.update (fun _ ↦ z0) (⟨0, hp.pos⟩ : Fin p) zq l).1 = 0 :=
              ⟨⟨0, hp.pos⟩, fun l hl ↦ by rw [Function.update_of_ne hl]⟩
            have hjk : Classical.choose hex = ⟨0, hp.pos⟩ := by
              by_contra hne
              have := Classical.choose_spec hex ⟨0, hp.pos⟩ (Ne.symm hne)
              rw [Function.update_self] at this
              exact Nat.ne_of_gt hq_pos this
            simp only [hne0, ↓reduceIte, eq_true hex, ↓reduceDIte, hjk, Function.update_self, zq] }
    rw [LinearEquiv.finrank_eq eR, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have hmul : p * (q - 1) = p * q - p := Nat.mul_sub_one p q
    have hle : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
    omega
  obtain ⟨eM, heM⟩ := exists_equiv_jordanBlock_of_finrank_ker_eq_one huM'_unip hker_M'
  -- Map `Rsub ⊆ M'` into `Fin (finrank K M') → K` and apply `blockCount_restrict_jordanBlock`.
  let R_in_M' : Submodule K M' := Rsub.comap M'.subtype
  have hR_in_M'_inv : ∀ v ∈ R_in_M', uM' v ∈ R_in_M' := fun v hv ↦ by
    change u v.1 ∈ Rsub
    change v.1 ∈ Rsub at hv
    rw [← hrange_eq_Rsub] at hv ⊢
    exact hrange_inv v.1 hv
  let W : Submodule K (Fin (finrank K M') → K) := R_in_M'.map eM.toLinearMap
  have hW_inv : ∀ w ∈ W, jordanBlock K (finrank K M') w ∈ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨uM' v, hR_in_M'_inv v hv, heM v⟩
  have hvR : ∀ v : LinearMap.range (X ^ (p - 1)), v.1 ∈ Rsub := fun v ↦ by
    rw [← hrange_eq_Rsub]; exact v.2
  let eRW : LinearMap.range (X ^ (p - 1)) ≃ₗ[K] W :=
    { toFun := fun v ↦ ⟨eM ⟨v.1, (hvR v).1⟩, ⟨⟨v.1, (hvR v).1⟩, hvR v, rfl⟩⟩
      invFun := fun w ↦ ⟨(eM.symm w.1).1, by
        obtain ⟨v, hv, hvw⟩ := w.2
        have heq : eM.symm w.1 = v := by rw [← hvw]; exact eM.symm_apply_apply v
        rw [heq, hrange_eq_Rsub]; exact hv⟩
      map_add' := fun v w ↦ Subtype.ext (by
        change eM (⟨v.1, (hvR v).1⟩ + ⟨w.1, (hvR w).1⟩) =
          eM ⟨v.1, (hvR v).1⟩ + eM ⟨w.1, (hvR w).1⟩
        exact map_add eM _ _)
      map_smul' := fun r v ↦ Subtype.ext (by
        change eM (r • ⟨v.1, (hvR v).1⟩) = r • eM ⟨v.1, (hvR v).1⟩
        exact map_smul eM r _)
      left_inv := fun v ↦ by
        apply Subtype.ext
        change (eM.symm (eM ⟨v.1, (hvR v).1⟩)).1 = v.1
        rw [eM.symm_apply_apply]
      right_inv := fun w ↦ Subtype.ext (eM.apply_symm_apply w.1) }
  have heRW_map : ∀ v, eRW (LinearMap.restrict u hrange_inv v) =
      LinearMap.restrict (jordanBlock K (finrank K M')) hW_inv (eRW v) := fun v ↦
    Subtype.ext (heM ⟨v.1, (hvR v).1⟩)
  have hdim_W : finrank K W = p * q - p + 2 := by
    rw [← LinearEquiv.finrank_eq eRW, LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hrange_eq_Rsub),
      hdim_Rsub]
  rw [blockCount_conj' _ _ eRW heRW_map d, blockCount_restrict_jordanBlock W hW_inv d, hdim_W]

end TopLayer

section LowerLayers

variable {K : Type*} [Field K]

/-- Decomposition `shift K (q + 1) = aOp + bOp + cOp` (`q ≥ 3`) separating endpoints
`E = {0, q}` from interior `T = {1, ..., q - 1}`. -/
private def aOp (K : Type*) [Field K] {q : ℕ} (hq : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if y.1 = 0 then v ⟨1, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by
    by_cases h : y.1 = 0 <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]
  map_smul' _ _ := funext fun y ↦ by
    by_cases h : y.1 = 0 <;> simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero,
      RingHom.id_apply]

private def bOp (K : Type*) [Field K] {q : ℕ} (_hq : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if h : 1 ≤ y.1 ∧ y.1 + 1 < q then v ⟨y.1 + 1, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by
    by_cases h : 1 ≤ y.1 ∧ y.1 + 1 < q
    · simp only [eq_true h, ↓reduceDIte, Pi.add_apply]
    · simp only [eq_false h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' _ _ := funext fun y ↦ by
    by_cases h : 1 ≤ y.1 ∧ y.1 + 1 < q
    · simp only [eq_true h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [eq_false h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply]

private def cOp (K : Type*) [Field K] {q : ℕ} (_hq : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if y.1 = q - 1 then v ⟨q, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by
    by_cases h : y.1 = q - 1 <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]
  map_smul' _ _ := funext fun y ↦ by
    by_cases h : y.1 = q - 1 <;> simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero,
      RingHom.id_apply]

private lemma shift_eq_aOp_add_bOp_add_cOp {q : ℕ} (hq : 3 ≤ q) :
    shift K (q + 1) = aOp K hq + bOp K hq + cOp K hq := by
  refine LinearMap.ext fun v ↦ funext fun y ↦ ?_
  simp only [LinearMap.add_apply, Pi.add_apply, shift, LinearMap.pi_apply, aOp, bOp, cOp,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hy0 : y.1 = 0
  · have hlt : y.1 + 1 < q + 1 := by omega
    have h1 : ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) := by omega
    have h2 : y.1 ≠ q - 1 := by omega
    simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, eq_false h1, h2, ↓reduceIte, add_zero]
    simp only [hy0, ↓reduceIte]
  · by_cases hmid : y.1 + 1 < q
    · have hlt : y.1 + 1 < q + 1 := by omega
      have h1 : 1 ≤ y.1 ∧ y.1 + 1 < q := by omega
      have h2 : y.1 ≠ q - 1 := by omega
      simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, hy0, ↓reduceIte, eq_true h1, h2, zero_add,
        add_zero]
    · by_cases hlast : y.1 = q - 1
      · have hlt : y.1 + 1 < q + 1 := by omega
        have h1 : ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) := by omega
        simp only [hlt, ↓reduceDIte, LinearMap.proj_apply, hy0, ↓reduceIte, eq_false h1, zero_add]
        simp only [hlast, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hlt : ¬ (y.1 + 1 < q + 1) := by have := y.2; omega
        have h1 : ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) := by omega
        simp only [hlt, ↓reduceDIte, LinearMap.zero_apply, hy0, ↓reduceIte, eq_false h1, hlast,
          add_zero]

/-- Helper: `BottomLayer 0 1 ≃ₗ[K] M` intertwining `bottomLayerMap 0 f _ 1` with `f`. -/
private def bottomLayerZeroOneEquiv {M : Type*} [AddCommGroup M] [Module K M] :
    BottomLayer (0 : Module.End K M) 1 ≃ₗ[K] M :=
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

private lemma bottomLayerZeroOneEquiv_map {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (hcomm : Commute (0 : Module.End K M) f)
    (z : BottomLayer (0 : Module.End K M) 1) :
    bottomLayerZeroOneEquiv (bottomLayerMap (0 : Module.End K M) f hcomm 1 z) =
      f (bottomLayerZeroOneEquiv z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v => rfl

private lemma blockCount_bottomLayerMap_zero_of_two_le {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (hcomm : Commute (0 : Module.End K M) f) {k : ℕ} (hk2 : 2 ≤ k) (d : ℕ) :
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

/-- Helper: `BottomLayer (LinearMap.piMap (fun _ : Fin p ↦ D)) k ≃ₗ[K] (Fin p → BottomLayer D k)`
intertwining `twistedCyclicOp K p A` with
`twistedCyclicOp K p (fun t ↦ bottomLayerMap D (A t) _ k)`. -/
private noncomputable def bottomLayerPiConstEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (p : ℕ) (D : Module.End K V) (k : ℕ) :
    BottomLayer (LinearMap.piMap (fun _ : Fin p ↦ D)) k ≃ₗ[K] (Fin p → BottomLayer D k) :=
  have hpi_pow : ∀ (m : ℕ) (x : Fin p → V) (t : Fin p),
      ((LinearMap.piMap (fun _ : Fin p ↦ D)) ^ m) x t = (D ^ m) (x t) := by
    intro m; induction m with
    | zero => intro x t; rfl
    | succ m ih =>
      intro x t
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.coe_piMap, Pi.map_apply, ih]
  let proj : layerNum (LinearMap.piMap (fun _ : Fin p ↦ D)) k →ₗ[K] (Fin p → BottomLayer D k) :=
    { toFun := fun v t ↦ Submodule.Quotient.mk ⟨v.1 t, by
        rcases v.2 with ⟨hker, ⟨w, hw⟩⟩
        refine ⟨?_, ⟨w t, ?_⟩⟩
        · change D (v.1 t) = 0
          have hk : LinearMap.piMap (fun _ : Fin p ↦ D) v.1 = 0 := hker
          exact congrFun hk t
        · rw [← hpi_pow (k - 1) w, hw]⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hker : LinearMap.ker proj = layerDen (LinearMap.piMap (fun _ : Fin p ↦ D)) k := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have hcoord : ∀ t : Fin p, v.1 t ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ k) := fun t ↦ by
        have ht := congrFun hv t
        change Submodule.Quotient.mk ⟨v.1 t, _⟩ = (0 : BottomLayer D k) at ht
        exact (Submodule.Quotient.mk_eq_zero (layerDen D k)).mp ht
      refine ⟨v.2.1, ?_⟩
      choose w hw using fun t ↦ (hcoord t).2
      exact ⟨w, funext fun t ↦ by rw [hpi_pow, hw t]; rfl⟩
    · rintro ⟨_, ⟨w, hw⟩⟩
      funext t
      change Submodule.Quotient.mk ⟨v.1 t, _⟩ = (0 : BottomLayer D k)
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨by
        have hk : LinearMap.piMap (fun _ : Fin p ↦ D) v.1 = 0 := v.2.1
        exact congrFun hk t, ⟨w t, by rw [← hpi_pow, hw]; rfl⟩⟩
  have hsurj : Function.Surjective proj := fun f ↦ by
    choose g hg using fun t ↦ Submodule.Quotient.mk_surjective _ (f t)
    have hv_mem : (fun t ↦ (g t).1) ∈ layerNum (LinearMap.piMap (fun _ : Fin p ↦ D)) k := by
      refine ⟨?_, ?_⟩
      · change LinearMap.piMap (fun _ : Fin p ↦ D) (fun t ↦ (g t).1) = 0
        funext t; exact (g t).2.1
      · choose w hw using fun t ↦ (g t).2.2
        exact ⟨w, funext fun t ↦ by rw [hpi_pow, hw t]⟩
    exact ⟨⟨fun t ↦ (g t).1, hv_mem⟩, funext fun t ↦ hg t⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective proj hsurj)

private lemma bottomLayerPiConstEquiv_twisted {V : Type*} [AddCommGroup V] [Module K V]
    (p : ℕ) [Fact p.Prime] (D : Module.End K V) (A : Fin p → Module.End K V)
    (hcomm : ∀ t, Commute D (A t)) (k : ℕ) :
    have hcommTw : Commute (LinearMap.piMap (fun _ : Fin p ↦ D)) (twistedCyclicOp K p A) := by
      rw [Commute, SemiconjBy]
      refine LinearMap.ext fun v ↦ funext fun t ↦ ?_
      simp only [Module.End.mul_apply, LinearMap.coe_piMap, Pi.map_apply, twistedCyclicOp,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ht0 : t.1 = 0
      · simp only [ht0, ↓reduceDIte]
        simpa [Module.End.mul_apply] using LinearMap.congr_fun (hcomm t).eq _
      · simp only [ht0, ↓reduceDIte]
        simpa [Module.End.mul_apply] using LinearMap.congr_fun (hcomm t).eq _
    ∀ z, bottomLayerPiConstEquiv p D k
        (bottomLayerMap (LinearMap.piMap (fun _ : Fin p ↦ D)) (twistedCyclicOp K p A)
          hcommTw k z) =
      twistedCyclicOp K p (fun t ↦ bottomLayerMap D (A t) (hcomm t) k)
        (bottomLayerPiConstEquiv p D k z) := by
  intro hcommTw z
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    funext t
    change Submodule.Quotient.mk ⟨twistedCyclicOp K p A v.1 t, _⟩ =
      twistedCyclicOp K p (fun t ↦ bottomLayerMap D (A t) (hcomm t) k)
        (fun s ↦ Submodule.Quotient.mk ⟨v.1 s, _⟩) t
    dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> rfl

/-- Helper for `theoremT_lower_layers_blockCount`: the `Q_univ` factor contributes `J_{p - 2}` at
layer `k = p - 1` and `0` at layers `1 ≤ k ≤ p - 2`. -/
private lemma theoremT_lower_Q_univ (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (c : ℕ) (hc : ¬ p ∣ c)
    (hcomm2 : Commute ((tenOp K p (jordanBlock K 2)) ^ p - 1) (cycShiftTuple K p (Fin 2))) :
    blockCount
      (bottomLayerMap ((tenOp K p (jordanBlock K 2)) ^ p - 1)
        (cycShiftTuple K p (Fin 2)) hcomm2 k) c =
      if k = p - 1 then blockCount (jordanBlock K (p - 2)) c else 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  let u2 : Module.End K ((Fin p → Fin 2) → K) := tenOp K p (jordanBlock K 2)
  let X2 : Module.End K ((Fin p → Fin 2) → K) := u2 ^ p - 1
  have hX2_eq : X2 = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
      (coordAct_pairwise (jordanBlock K 2) Finset.univ) - 1 := by
    dsimp [X2, u2]; rw [tenOp_pow_p]
  have hcomm_u2 : Commute X2 u2 := commute_pow_sub_one u2 p
  have hs2_comm_X2 : ∀ w, coordAct ⟨0, hp.pos⟩ (shift K 2) (X2 w) =
      X2 (coordAct ⟨0, hp.pos⟩ (shift K 2) w) := by
    have hcomm0' : Commute (coordAct ⟨0, hp.pos⟩ (shift K 2))
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
          (coordAct_pairwise (jordanBlock K 2) Finset.univ)) := by
      refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hp.pos⟩
      · subst hj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
        congr 1; simp [jordanBlock, mul_add, add_mul]
      · exact coordAct_comm (Ne.symm hj) (shift K 2) (jordanBlock K 2)
    intro w; rw [hX2_eq]
    simpa [Module.End.mul_apply] using
      LinearMap.congr_fun (hcomm0'.sub_right (Commute.one_right _)).eq w
  have hcyc2_comm_X2 : ∀ w, cycShiftTuple K p (Fin 2) (X2 w) =
      X2 (cycShiftTuple K p (Fin 2) w) := fun w ↦
    LinearMap.congr_fun hcomm2.eq.symm w
  have hu2_split : u2 = cycShiftTuple K p (Fin 2) +
      (coordAct ⟨0, hp.pos⟩ (shift K 2)).comp (cycShiftTuple K p (Fin 2)) := by
    dsimp only [u2, tenOp]
    rw [jordanBlock, coordAct_add, coordAct_one, add_mul, one_mul]; rfl
  have hFk_eq : bottomLayerMap X2 u2 hcomm_u2 k =
      bottomLayerMap X2 (cycShiftTuple K p (Fin 2)) hcomm2 k := by
    have hs2_zero : bottomLayerHom X2 X2 (coordAct ⟨0, hp.pos⟩ (shift K 2)) hs2_comm_X2 k = 0 := by
      have h0 := bottomLayerHom_coordAct_zero_shift2_eq_zero (K := K) p hk1 hkp
      have hEq : ∀ (D₁ D₂ : Module.End K ((Fin p → Fin 2) → K))
          (h₁ : ∀ w, coordAct ⟨0, hp.pos⟩ (shift K 2) (D₁ w) =
            D₁ (coordAct ⟨0, hp.pos⟩ (shift K 2) w))
          (h₂ : ∀ w, coordAct ⟨0, hp.pos⟩ (shift K 2) (D₂ w) =
            D₂ (coordAct ⟨0, hp.pos⟩ (shift K 2) w)),
          D₁ = D₂ → bottomLayerHom D₁ D₁ (coordAct ⟨0, hp.pos⟩ (shift K 2)) h₁ k = 0 →
            bottomLayerHom D₂ D₂ (coordAct ⟨0, hp.pos⟩ (shift K 2)) h₂ k = 0 := by
        rintro D₁ _ h₁ h₂ rfl hz; exact hz
      exact hEq _ _ _ _ hX2_eq.symm h0
    rw [← bottomLayerHom_eq_bottomLayerMap, ← bottomLayerHom_eq_bottomLayerMap]
    have hsplit : bottomLayerHom X2 X2 u2
          (fun w ↦ by simpa [Module.End.mul_apply] using
            (LinearMap.congr_fun hcomm_u2.eq w).symm) k =
        bottomLayerHom X2 X2 (cycShiftTuple K p (Fin 2)) hcyc2_comm_X2 k +
        (bottomLayerHom X2 X2 (coordAct ⟨0, hp.pos⟩ (shift K 2)) hs2_comm_X2 k).comp
          (bottomLayerHom X2 X2 (cycShiftTuple K p (Fin 2)) hcyc2_comm_X2 k) := by
      rw [bottomLayerHom_comp, ← bottomLayerHom_add]
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      congr 1; exact Subtype.ext (LinearMap.congr_fun hu2_split v.1)
    rw [hsplit, hs2_zero, LinearMap.zero_comp, add_zero]
  change blockCount (bottomLayerMap X2 (cycShiftTuple K p (Fin 2)) hcomm2 k) c = _
  rw [← hFk_eq]
  -- Compute `blockCount (bottomLayerMap X2 u2 hcomm_u2 k) c` via `tenOp_jordanBlock_two_sameModIp`.
  have hu2_nil : (u2 - 1) ^ (p * p ^ 1) = 0 := by
    have h1 := tenOp_inflation (K := K) p (k := 1) (h := jordanBlock K 2) (by
      rw [jordanBlock_sub_one, pow_one, show p = 2 + (p - 2) by omega, pow_add, shift_pow_self,
        zero_mul])
    simpa [pow_succ'] using h1
  have hF_nil : (bottomLayerMap X2 u2 hcomm_u2 k - 1) ^ p = 0 := by
    have hpow : ∀ (m : ℕ) (z : BottomLayer X2 k),
        ((bottomLayerMap X2 u2 hcomm_u2 k - 1) ^ m) z =
          bottomLayerHom X2 X2 ((u2 - 1) ^ m)
            (fun w ↦ by
              have hcm : Commute X2 ((u2 - 1) ^ m) :=
                ((commute_pow_sub_one u2 p).sub_right (Commute.one_right _)).pow_right m
              simpa [Module.End.mul_apply] using (LinearMap.congr_fun hcm.eq w).symm) k z := by
      intro m
      induction m with
      | zero => intro z; induction z using Submodule.Quotient.induction_on with | H v => rfl
      | succ m ih =>
        intro z
        rw [pow_succ', Module.End.mul_apply, ih]
        induction z using Submodule.Quotient.induction_on with
        | H v =>
          simp only [LinearMap.sub_apply, Module.End.one_apply, bottomLayerHom_mkQ,
            bottomLayerMap_mkQ, ← Submodule.Quotient.mk_sub]
          congr 1; apply Subtype.ext
          change u2 (((u2 - 1) ^ m) v.1) - ((u2 - 1) ^ m) v.1 = ((u2 - 1) ^ (m + 1)) v.1
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
    refine LinearMap.ext fun z ↦ ?_
    rw [hpow p z, LinearMap.zero_apply]
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      simp only [bottomLayerHom_mkQ]
      have hup : (u2 - 1) ^ p = X2 := by
        have h := sub_one_pow_prime_pow p u2 1
        rw [pow_one] at h; exact h
      have hv0 : ((u2 - 1) ^ p) v.1 = 0 := by rw [hup]; exact LinearMap.mem_ker.mp v.2.1
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by
        change ((u2 - 1) ^ p) v.1 ∈ LinearMap.ker X2 ⊓ LinearMap.range (X2 ^ k)
        rw [hv0]; exact Submodule.zero_mem _)
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ hc (h0 ▸ dvd_zero p)
  by_cases hcp : c < p
  · have hX2_p1 : X2 = u2 ^ (p ^ 1) - 1 := by simp [X2]
    have hbl_u2 := blockCount_bottomLayerMap_lt (K := K) p (i := 1) hu2_nil
      hk1 (by omega : k ≤ p) hc_pos (by simpa using hcp)
    have hJm_nil : (jordanBlock K (p ^ 2 - p + 2) - 1) ^ (p * p ^ 1) = 0 := by
      rw [jordanBlock_sub_one, pow_one, ← sq]
      have h1 : p ≤ p ^ 2 := by nlinarith
      have hle : p ^ 2 - p + 2 ≤ p ^ 2 := by omega
      have hexp : shift K (p ^ 2 - p + 2) ^ (p ^ 2) =
          shift K (p ^ 2 - p + 2) ^ ((p ^ 2 - p + 2) + (p ^ 2 - (p ^ 2 - p + 2))) :=
        congrArg _ (by omega)
      rw [hexp, pow_add, shift_pow_self, zero_mul]
    have hbl_J := blockCount_bottomLayerMap_lt (K := K) p (i := 1) hJm_nil
      hk1 (by omega : k ≤ p) hc_pos (by simpa using hcp)
    have hndvd1 : ¬ p ∣ (p ^ 1 * (k - 1) + c) := fun h ↦ hc (by
      rw [pow_one] at h; exact (Nat.dvd_add_right (dvd_mul_right p (k - 1))).mp h)
    have hndvd2 : ¬ p ∣ (p ^ 1 * (k + 1) - c) := fun h ↦ hc (by
      rw [pow_one] at h
      have hle : c ≤ p * (k + 1) := le_trans hcp.le (Nat.le_mul_of_pos_right p (Nat.succ_pos k))
      exact (Nat.dvd_sub_iff_right hle (dvd_mul_right p (k + 1))).mp h)
    have h1 := tenOp_jordanBlock_two_sameModIp (K := K) p hp_odd _ hndvd1
    have h2 := tenOp_jordanBlock_two_sameModIp (K := K) p hp_odd _ hndvd2
    have hcongr_u2 : blockCount (bottomLayerMap X2 u2 hcomm_u2 k) c =
        blockCount (bottomLayerMap (u2 ^ (p ^ 1) - 1) u2 (commute_pow_sub_one u2 (p ^ 1)) k) c :=
      blockCount_bottomLayerMap_congr hX2_p1 _ _ k c
    rw [hcongr_u2, hbl_u2, h1, h2, ← hbl_J, blockCount_bottomLayerMap_jordanBlock p 1]
    rw [pow_one]
    have hm_eq : p ^ 2 - p + 2 = (p - 1) * p + 2 := by
      have h1' : p * (p - 1) + p = p ^ 2 := by
        rw [sq, ← Nat.mul_add_one, Nat.sub_add_cancel hp.one_le]
      rw [mul_comm]; omega
    by_cases hkeq : k = p - 1
    · subst hkeq
      simp only [↓reduceIte]
      have hlen : min p (p ^ 2 - p + 2 - (p - 1 - 1) * p) -
          min p (p ^ 2 - p + 2 - (p - 1) * p) = p - 2 := by
        rw [hm_eq]
        have hsub1 : (p - 1) * p + 2 - (p - 1 - 1) * p = p + 2 := by
          have : (p - 1) * p = (p - 1 - 1) * p + p := by
            rw [← Nat.add_one_mul, show p - 1 - 1 + 1 = p - 1 by omega]
          omega
        rw [hsub1, Nat.add_sub_cancel_left]
        have hmin1 : min p (p + 2) = p := min_eq_left (by omega)
        have hmin2 : min p 2 = 2 := min_eq_right (by omega)
        rw [hmin1, hmin2]
      rw [hlen]
    · simp only [hkeq, ↓reduceIte]
      have hlen0 : min p (p ^ 2 - p + 2 - (k - 1) * p) -
          min p (p ^ 2 - p + 2 - k * p) = 0 := by
        rw [hm_eq]
        have hle1 : p ≤ (p - 1) * p + 2 - (k - 1) * p := by
          have : (k - 1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.succ_mul] at this; omega
        have hle2 : p ≤ (p - 1) * p + 2 - k * p := by
          have : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.succ_mul] at this; omega
        rw [min_eq_left hle1, min_eq_left hle2, Nat.sub_self]
      rw [hlen0, blockCount_of_subsingleton]
  · have hcgt : p < c := by
      have hne : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
      omega
    rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hF_nil hcgt]
    split_ifs
    · rw [blockCount_jordanBlock K (by omega : 0 < p - 2) c]
      simp [show c ≠ p - 2 by omega]
    · rfl

private abbrev lowerSuppE (p q : ℕ) (α : Fin p → Fin (q + 1)) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ (α j).1 = 0 ∨ (α j).1 = q

private abbrev LowerMidSub (p : ℕ) := {S : Finset (Fin p) // S ≠ ∅ ∧ S ≠ Finset.univ}

private abbrev LowerIdxMid (p q : ℕ) :=
  {α : Fin p → Fin (q + 1) // lowerSuppE p q α ≠ ∅ ∧ lowerSuppE p q α ≠ Finset.univ}

private abbrev lowerToT {q : ℕ} (hq : 3 ≤ q) (t : Fin (q - 1)) : Fin (q + 1) := ⟨t.1 + 1, by omega⟩

private abbrev lowerToE {q : ℕ} (hq : 3 ≤ q) (b : Fin 2) : Fin (q + 1) :=
  if b.1 = 0 then ⟨0, by omega⟩ else ⟨q, by omega⟩

private abbrev lowerFromE {q : ℕ} (y : Fin (q + 1)) : Fin 2 :=
  if y.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private def lowerExtMid (K : Type*) [Field K] (p q : ℕ) :
    (LowerIdxMid p q → K) →ₗ[K] ((Fin p → Fin (q + 1)) → K) where
  toFun w α := if h : lowerSuppE p q α ≠ ∅ ∧ lowerSuppE p q α ≠ Finset.univ then w ⟨α, h⟩ else 0
  map_add' _ _ := funext fun α ↦ by
    by_cases h : lowerSuppE p q α ≠ ∅ ∧ lowerSuppE p q α ≠ Finset.univ
    · simp only [eq_true h, ↓reduceDIte, Pi.add_apply]
    · simp only [eq_false h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' _ _ := funext fun α ↦ by
    by_cases h : lowerSuppE p q α ≠ ∅ ∧ lowerSuppE p q α ≠ Finset.univ
    · simp only [eq_true h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [eq_false h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply]

private def lowerResMid (K : Type*) [Field K] (p q : ℕ) :
    ((Fin p → Fin (q + 1)) → K) →ₗ[K] (LowerIdxMid p q → K) where
  toFun v x := v x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper for `theoremT_lower_layers_blockCount`: the middle factor `Q_mid` decomposes into
free `τ`-orbits of size `p` and contributes `0` mod `I_p` via `twistedCyclicOp_conj_cyclicIndOp`
and `inIp_of_cyclic_pieces`. -/
private lemma theoremT_lower_Q_mid (p : ℕ) [Fact p.Prime] [CharP K p]
    {i : ℕ} (hq_ge : 3 ≤ p ^ i) (k c : ℕ) (hc : ¬ p ∣ c)
    (h₀ : Module.End K (Fin (p ^ i + 1) → K))
    (X u' : Module.End K ((Fin p → Fin (p ^ i + 1)) → K))
    (hX_eq : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
      (coordAct_pairwise h₀ Finset.univ) - 1)
    (hu'_eq : u' = tenOp K p (1 + bOp K hq_ge))
    (htoE_fromE : ∀ y : Fin (p ^ i + 1), (y.1 = 0 ∨ y.1 = p ^ i) →
      lowerToE hq_ge (lowerFromE y) = y)
    (hfromE_toE : ∀ b : Fin 2, lowerFromE (lowerToE hq_ge b) = b)
    (htoE_mem : ∀ b : Fin 2, (lowerToE hq_ge b).1 = 0 ∨ (lowerToE hq_ge b).1 = p ^ i)
    (htoT_not : ∀ t : Fin (p ^ i - 1), ¬ ((lowerToT hq_ge t).1 = 0 ∨ (lowerToT hq_ge t).1 = p ^ i))
    (h1b_single_T : ∀ (y : Fin (p ^ i + 1)) (z : Fin (p ^ i - 1)),
      (1 + bOp K hq_ge) (Pi.single y (1 : K)) (lowerToT hq_ge z) =
        if h : 1 ≤ y.1 ∧ y.1 < p ^ i then
          jordanBlock K (p ^ i - 1) (Pi.single ⟨y.1 - 1, by omega⟩ 1) z
        else 0)
    (h1b_single_E : ∀ (y : Fin (p ^ i + 1)) (b : Fin 2),
      (1 + bOp K hq_ge) (Pi.single y (1 : K)) (lowerToE hq_ge b) =
        if y = lowerToE hq_ge b then 1 else 0)
    (hh0_single_T : ∀ (y : Fin (p ^ i + 1)) (z : Fin (p ^ i - 1)),
      h₀ (Pi.single y (1 : K)) (lowerToT hq_ge z) = if y = lowerToT hq_ge z then 1 else 0)
    (hh0_single_E : ∀ (y : Fin (p ^ i + 1)) (b : Fin 2),
      h₀ (Pi.single y (1 : K)) (lowerToE hq_ge b) =
        if _ : y.1 = 0 ∨ y.1 = p ^ i then
          jordanBlock K 2 (Pi.single (lowerFromE y) 1) b
        else 0)
    (hcommMid : Commute
      ((lowerResMid K p (p ^ i)).comp (X.comp (lowerExtMid K p (p ^ i))))
      ((lowerResMid K p (p ^ i)).comp (u'.comp (lowerExtMid K p (p ^ i))))) :
    blockCount
      (bottomLayerMap
        ((lowerResMid K p (p ^ i)).comp (X.comp (lowerExtMid K p (p ^ i))))
        ((lowerResMid K p (p ^ i)).comp (u'.comp (lowerExtMid K p (p ^ i))))
        hcommMid k) c = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ i
  have hq_pos : 0 < q := by omega
  let σ := cycPerm p hp.pos
  let suppE := lowerSuppE p q
  let MidSub := LowerMidSub p
  let IdxMid := LowerIdxMid p q
  let toT := lowerToT hq_ge
  let toE := lowerToE hq_ge
  let fromE := @lowerFromE q
  let extMid := lowerExtMid K p q
  let resMid := lowerResMid K p q
  let Xmid : Module.End K (IdxMid → K) := resMid.comp (X.comp extMid)
  let u'mid : Module.End K (IdxMid → K) := resMid.comp (u'.comp extMid)
  let τ : Equiv.Perm MidSub :=
    { toFun := fun S ↦ ⟨S.1.map σ.toEmbedding, by
        refine ⟨fun h ↦ S.2.1 (Finset.map_eq_empty.mp h), fun h ↦ S.2.2 ?_⟩
        ext a; simp only [Finset.mem_univ, iff_true]
        have hm : σ a ∈ S.1.map σ.toEmbedding := by rw [h]; exact Finset.mem_univ _
        obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hm
        exact σ.injective hEq ▸ hb⟩
      invFun := fun S ↦ ⟨S.1.map σ.symm.toEmbedding, by
        refine ⟨fun h ↦ S.2.1 (Finset.map_eq_empty.mp h), fun h ↦ S.2.2 ?_⟩
        ext a; simp only [Finset.mem_univ, iff_true]
        have hm : σ.symm a ∈ S.1.map σ.symm.toEmbedding := by rw [h]; exact Finset.mem_univ _
        obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hm
        exact σ.symm.injective hEq ▸ hb⟩
      left_inv := fun S ↦ Subtype.ext (by
        ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, hEq⟩; rw [Equiv.symm_apply_apply] at hEq; exact hEq ▸ hb
        · intro ha; exact ⟨σ a, ⟨a, ha, rfl⟩, Equiv.symm_apply_apply σ a⟩)
      right_inv := fun S ↦ Subtype.ext (by
        ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, hEq⟩; rw [Equiv.apply_symm_apply] at hEq; exact hEq ▸ hb
        · intro ha; exact ⟨σ.symm a, ⟨a, ha, rfl⟩, Equiv.apply_symm_apply σ a⟩) }
  have hτ_pow : ∀ (m : ℕ) (S : MidSub), ((τ ^ m) S).1 = S.1.map (σ ^ m).toEmbedding := by
    intro m
    induction m with
    | zero => intro S; ext a; simp [Equiv.Perm.one_def]
    | succ m ih =>
      intro S
      rw [pow_succ', Equiv.Perm.mul_apply]
      ext a
      change a ∈ (τ ((τ ^ m) S)).1 ↔ _
      simp only [τ, Equiv.coe_fn_mk, Finset.mem_map, Equiv.coe_toEmbedding, ih]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨(σ ^ m) b, ⟨b, hb, rfl⟩, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hτp : τ ^ p = 1 := by
    ext S a
    change a ∈ ((τ ^ p) S).1 ↔ a ∈ S.1
    rw [hτ_pow, cycPerm_pow_self]; simp [Equiv.Perm.one_def]
  have hfree_sub : ∀ (S : MidSub) (t : Fin p), 0 < t.1 → (τ ^ t.1) S ≠ S := by
    intro S t ht hfix
    have hcard_pos : 1 ≤ S.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr S.2.1)
    have hcard_lt : S.1.card < p := by
      have hle := Finset.card_le_univ S.1
      rw [Fintype.card_fin] at hle
      exact lt_of_le_of_ne hle fun heq ↦ S.2.2 (Finset.eq_univ_of_card S.1 (by simpa using heq))
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr S.2.1
    have hstep : ∀ n : ℕ, (σ ^ (n * t.1)) a₀ ∈ S.1 := by
      intro n
      induction n with
      | zero => simpa using ha₀
      | succ n ih =>
        have hmem : (σ ^ t.1) ((σ ^ (n * t.1)) a₀) ∈ ((τ ^ t.1) S).1 := by
          rw [hτ_pow]; exact Finset.mem_map.mpr ⟨_, ih, rfl⟩
        rw [hfix] at hmem
        rwa [← Equiv.Perm.mul_apply, ← pow_add, show t.1 + n * t.1 = (n + 1) * t.1 by ring]
          at hmem
    have huniv : S.1 = Finset.univ := by
      ext b
      simp only [Finset.mem_univ, iff_true]
      let diff : ZMod p := ((b.1 : ZMod p) - (a₀.1 : ZMod p)) * ((t.1 : ZMod p)⁻¹)
      let n := diff.val
      have hmul_zmod : ((n * t.1 : ℕ) : ZMod p) = (b.1 : ZMod p) - (a₀.1 : ZMod p) := by
        have ht_ne : (t.1 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ t.1 := (ZMod.natCast_eq_zero_iff t.1 p).mp h0
          exact absurd (Nat.le_of_dvd ht hdvd) (not_le.mpr t.2)
        push_cast
        rw [show (n : ZMod p) = diff from ZMod.natCast_zmod_val diff]
        dsimp [diff]; rw [mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
      have hmod : (a₀.1 + n * t.1) % p = b.1 := by
        have h1 : ((a₀.1 + n * t.1 : ℕ) : ZMod p) = (b.1 : ZMod p) := by
          rw [Nat.cast_add, hmul_zmod]; ring
        have h2 : ((a₀.1 + n * t.1) % p) = b.1 % p :=
          (ZMod.natCast_eq_natCast_iff' _ _ p).mp h1
        rwa [Nat.mod_eq_of_lt b.2] at h2
      have hEq : (σ ^ (n * t.1)) a₀ = b := Fin.ext (by rw [cycPerm_pow]; exact hmod)
      exact hEq ▸ hstep n
    exact S.2.2 huniv
  let rel : Setoid MidSub :=
    { r := fun S₁ S₂ ↦ ∃ t : Fin p, (τ ^ t.1) S₁ = S₂
      iseqv :=
        { refl := fun S ↦ ⟨⟨0, hp.pos⟩, by simp⟩
          symm := fun {S₁ S₂} ⟨t, ht⟩ ↦
            ⟨⟨(p - t.1) % p, Nat.mod_lt _ hp.pos⟩, by
              change (τ ^ ((p - t.1) % p)) S₂ = S₁
              by_cases ht0 : t.1 = 0
              · rw [ht0, pow_zero, Equiv.Perm.one_apply] at ht
                rw [ht0, Nat.sub_zero, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
                exact ht.symm
              · rw [Nat.mod_eq_of_lt (by omega : p - t.1 < p), ← ht, ← Equiv.Perm.mul_apply,
                  ← pow_add, Nat.sub_add_cancel t.2.le, hτp]; rfl⟩
          trans := fun {S₁ S₂ S₃} ⟨t₁, h1⟩ ⟨t₂, h2⟩ ↦
            ⟨⟨(t₁.1 + t₂.1) % p, Nat.mod_lt _ hp.pos⟩, by
              have hsum : τ ^ (t₁.1 + t₂.1) = τ ^ ((t₁.1 + t₂.1) % p) := by
                conv_lhs => rw [← Nat.div_add_mod (t₁.1 + t₂.1) p]
                rw [pow_add, pow_mul, hτp, one_pow, one_mul]
              change (τ ^ ((t₁.1 + t₂.1) % p)) S₁ = S₃
              rw [← hsum, add_comm, pow_add, Equiv.Perm.mul_apply, h1, h2]⟩ } }
  let Orb := Quotient rel
  let dimOf (S : MidSub) (j : Fin p) : ℕ := if j ∈ S.1 then 2 else q - 1
  let DPi (S : MidSub) := (∀ j : Fin p, Fin (dimOf S j)) → K
  have huniq : ∀ (S : MidSub) (t₁ t₂ : Fin p), (τ ^ t₁.1) S = (τ ^ t₂.1) S → t₁ = t₂ := by
    intro S t₁ t₂ hEq
    by_contra hne
    let d : Fin p := ⟨(t₁.1 + p - t₂.1) % p, Nat.mod_lt _ hp.pos⟩
    have hd_pos : 0 < d.1 := by
      have hne' : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h)
      dsimp [d]
      by_cases hlt : t₂.1 < t₁.1
      · rw [show t₁.1 + p - t₂.1 = (t₁.1 - t₂.1) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : t₁.1 - t₂.1 < p)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : t₁.1 + p - t₂.1 < p)]; omega
    have hfix : (τ ^ d.1) S = S := by
      have hpow_d : τ ^ d.1 * τ ^ t₂.1 = τ ^ t₁.1 := by
        rw [← pow_add]
        have hmod : (d.1 + t₂.1) % p = t₁.1 := by
          dsimp [d]
          by_cases hlt : t₂.1 ≤ t₁.1
          · rw [show t₁.1 + p - t₂.1 = (t₁.1 - t₂.1) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : t₁.1 - t₂.1 < p), Nat.sub_add_cancel hlt,
              Nat.mod_eq_of_lt t₁.2]
          · rw [Nat.mod_eq_of_lt (by omega : t₁.1 + p - t₂.1 < p),
              show t₁.1 + p - t₂.1 + t₂.1 = t₁.1 + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt t₁.2]
        conv_lhs => rw [← Nat.div_add_mod (d.1 + t₂.1) p]
        rw [pow_add, pow_mul, hτp, one_pow, one_mul, hmod]
      have h1 : (τ ^ t₂.1) ((τ ^ d.1) S) = (τ ^ t₂.1) S := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
          ← Equiv.Perm.mul_apply, hpow_d, hEq]
      exact (τ ^ t₂.1).injective h1
    exact hfree_sub S d hd_pos hfix
  have horb_ex : ∀ S : MidSub, ∃ t : Fin p, (τ ^ t.1) (Quotient.mk rel S).out = S := fun S ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk rel S))
  -- Coordinate conversion between `Fin (dimOf S j)` and `Fin (q + 1)`.
  let liftCoord (S : MidSub) (j : Fin p) (a : Fin (dimOf S j)) : Fin (q + 1) :=
    if hj : j ∈ S.1 then
      toE ⟨a.1, by
        have h := a.2; have hd : dimOf S j = 2 := by simp only [dimOf, hj, ↓reduceIte]
        omega⟩
    else
      toT ⟨a.1, by
        have h := a.2; have hd : dimOf S j = q - 1 := by simp only [dimOf, hj, ↓reduceIte]
        omega⟩
  have hlift_mem : ∀ S j a, ((liftCoord S j a).1 = 0 ∨ (liftCoord S j a).1 = q) ↔ j ∈ S.1 := by
    intro S j a; dsimp only [liftCoord]
    by_cases hj : j ∈ S.1
    · simp only [hj, ↓reduceDIte, iff_true]; exact htoE_mem _
    · simp only [hj, ↓reduceDIte, iff_false]; exact htoT_not _
  let dropCoord (S : MidSub) (j : Fin p) (y : Fin (q + 1))
      (hy : (y.1 = 0 ∨ y.1 = q) ↔ j ∈ S.1) : Fin (dimOf S j) :=
    if hj : j ∈ S.1 then
      ⟨(fromE y).1, by
        have h := (fromE y).2; have hd : dimOf S j = 2 := by simp only [dimOf, hj, ↓reduceIte]
        omega⟩
    else ⟨y.1 - 1, by
      have hnot : ¬ (y.1 = 0 ∨ y.1 = q) := mt hy.mp hj
      have := y.2; have hd : dimOf S j = q - 1 := by simp only [dimOf, hj, ↓reduceIte]
      omega⟩
  have hlift_drop : ∀ S j y hy, liftCoord S j (dropCoord S j y hy) = y := fun S j y hy ↦ by
    dsimp only [liftCoord, dropCoord]
    by_cases hj : j ∈ S.1
    · simp only [hj, ↓reduceDIte]
      exact htoE_fromE y (hy.mpr hj)
    · simp only [hj, ↓reduceDIte]
      have hnot : ¬ (y.1 = 0 ∨ y.1 = q) := mt hy.mp hj
      apply Fin.ext; dsimp [toT, lowerToT]; omega
  have hdrop_lift : ∀ S j a hy, dropCoord S j (liftCoord S j a) hy = a := fun S j a hy ↦ by
    dsimp only [liftCoord, dropCoord, toE, fromE]
    by_cases hj : j ∈ S.1
    · simp only [hj, ↓reduceDIte]
      apply Fin.ext
      have := hfromE_toE ⟨a.1, by
        have h := a.2; have hd : dimOf S j = 2 := by simp only [dimOf, hj, ↓reduceIte]
        omega⟩
      exact congrArg (Fin.val : Fin 2 → ℕ) this
    · simp only [hj, ↓reduceDIte]
      exact Fin.ext (Nat.add_sub_cancel a.1 1)
  -- Bijection `IdxMid ≃ Σ (o : Orb), Fin p × (∀ j, Fin (dimOf o.out j))`.
  let sigmaToIdx (s : Σ o : Orb, Fin p × (∀ j : Fin p, Fin (dimOf o.out j))) : IdxMid :=
    let S₀ := s.1.out
    let t := s.2.1
    let β := s.2.2
    ⟨fun i ↦ liftCoord S₀ ((σ ^ t.1).symm i) (β ((σ ^ t.1).symm i)), by
      have hsupp : lowerSuppE p q (fun i ↦ liftCoord S₀ ((σ ^ t.1).symm i) (β ((σ ^ t.1).symm i))) =
          ((τ ^ t.1) S₀).1 := by
        ext i
        simp only [lowerSuppE, Finset.mem_filter, Finset.mem_univ, true_and, hlift_mem, hτ_pow,
          Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro h; exact ⟨(σ ^ t.1).symm i, h, Equiv.apply_symm_apply _ _⟩
        · rintro ⟨a, ha, rfl⟩; simpa using ha
      rw [hsupp]; exact ((τ ^ t.1) S₀).2⟩
  let idxToSigma (x : IdxMid) : Σ o : Orb, Fin p × (∀ j : Fin p, Fin (dimOf o.out j)) :=
    let S : MidSub := ⟨suppE x.1, x.2⟩
    let o : Orb := Quotient.mk rel S
    let t : Fin p := Classical.choose (horb_ex S)
    ⟨o, t, fun j ↦ dropCoord o.out j (x.1 ((σ ^ t.1) j)) (by
      have ht : (τ ^ t.1) o.out = S := Classical.choose_spec (horb_ex S)
      have h1 : ((x.1 ((σ ^ t.1) j)).1 = 0 ∨ (x.1 ((σ ^ t.1) j)).1 = q) ↔
          (σ ^ t.1) j ∈ S.1 := by simp [S, suppE, lowerSuppE]
      rw [h1, ← ht, hτ_pow]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, hEq⟩; exact (σ ^ t.1).injective hEq ▸ ha
      · intro hj; exact ⟨j, hj, rfl⟩)⟩
  have hleft : Function.LeftInverse sigmaToIdx idxToSigma := fun x ↦ by
    apply Subtype.ext; funext i
    dsimp only [sigmaToIdx, idxToSigma]
    simp only [hlift_drop, Equiv.apply_symm_apply]
  have hright : Function.RightInverse sigmaToIdx idxToSigma := by
    rintro ⟨o, t, β⟩
    let S : MidSub := ⟨suppE (sigmaToIdx ⟨o, t, β⟩).1, (sigmaToIdx ⟨o, t, β⟩).2⟩
    have hS_eq : S = (τ ^ t.1) o.out := by
      apply Subtype.ext; ext i
      simp only [S, sigmaToIdx, suppE, Finset.mem_filter, Finset.mem_univ, true_and, hlift_mem,
        hτ_pow, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨(σ ^ t.1).symm i, h, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    have ho_eq : Quotient.mk rel S = o := by
      have h1 : rel.r o.out S := ⟨t, hS_eq.symm⟩
      exact (Quotient.sound (rel.iseqv.symm h1)).trans (Quotient.out_eq o)
    refine Sigma.ext ho_eq ?_
    have hpair : ∀ (o' : Orb) (ho' : o' = o) (t' : Fin p) (ht' : (τ ^ t'.1) o'.out = S),
        HEq (t', fun j ↦ dropCoord o'.out j
            (liftCoord o.out ((σ ^ t.1).symm ((σ ^ t'.1) j))
              (β ((σ ^ t.1).symm ((σ ^ t'.1) j))))
            (by
              rw [hlift_mem]
              have h1 : (σ ^ t'.1) j ∈ S.1 ↔ j ∈ o'.out.1 := by
                rw [← ht', hτ_pow]
                simp only [Finset.mem_map, Equiv.coe_toEmbedding]
                constructor
                · rintro ⟨a, ha, hEq⟩; exact (σ ^ t'.1).injective hEq ▸ ha
                · intro hj; exact ⟨j, hj, rfl⟩
              have h2 : (σ ^ t'.1) j ∈ S.1 ↔ (σ ^ t.1).symm ((σ ^ t'.1) j) ∈ o.out.1 := by
                rw [hS_eq, hτ_pow]
                simp only [Finset.mem_map, Equiv.coe_toEmbedding]
                constructor
                · rintro ⟨a, ha, hEq⟩
                  have : (σ ^ t.1).symm ((σ ^ t'.1) j) = a := by rw [← hEq]; simp
                  rwa [this]
                · intro h; exact ⟨_, h, Equiv.apply_symm_apply _ _⟩
              exact h2.symm.trans h1)) (t, β) := by
      intro o' ho' t' ht'
      subst ho'
      have htEq : t' = t := huniq o'.out t' t (ht'.trans hS_eq)
      subst htEq
      rw [heq_eq_eq]
      refine Prod.ext rfl (funext fun j ↦ ?_)
      have h1 : ∀ (a : Fin p) (h : a = j),
          dropCoord o'.out j (liftCoord o'.out a (β a))
            (by rw [hlift_mem, h]) = β j := by
        rintro _ rfl; exact hdrop_lift _ _ _ (hlift_mem _ _ _)
      exact h1 ((σ ^ t'.1).symm ((σ ^ t'.1) j)) (Equiv.symm_apply_apply _ _)
    exact hpair (Quotient.mk rel S) ho_eq (Classical.choose (horb_ex S))
      (Classical.choose_spec (horb_ex S))
  let eMid : (IdxMid → K) ≃ₗ[K] (∀ o : Orb, Fin p → DPi o.out) :=
    { toFun := fun v o t β ↦ v (sigmaToIdx ⟨o, t, β⟩)
      invFun := fun w x ↦
        let s := idxToSigma x
        w s.1 s.2.1 s.2.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ by dsimp; rw [hleft]
      right_inv := fun w ↦ funext fun o ↦ funext fun t ↦ funext fun β ↦ by
        dsimp
        have hr := hright ⟨o, t, β⟩
        rcases h : idxToSigma (sigmaToIdx ⟨o, t, β⟩) with ⟨o', t', β'⟩
        rw [h] at hr; cases hr; rfl }
  -- Define per-orbit `D_o` and twisted cyclic operators `Aop o.out t`.
  let hOrb (S₀ : MidSub) (j : Fin p) : Module.End K (Fin (dimOf S₀ j) → K) :=
    if hj : j ∈ S₀.1 then
      (LinearEquiv.funCongrLeft K K (finCongr (show dimOf S₀ j = 2 by simp [dimOf, hj]))).conj
        (jordanBlock K 2)
    else 1
  let Dorb (S₀ : MidSub) : Module.End K (DPi S₀) :=
    Finset.univ.noncommProd (fun j : Fin p ↦ dCoordAct (dimOf S₀) j (hOrb S₀ j))
      (dCoordAct_pairwise' (dimOf S₀) (hOrb S₀) Finset.univ) - 1
  let jOf (t : Fin p) : Fin p := (σ ^ t.1).symm ⟨0, hp.pos⟩
  let gOrb (S₀ : MidSub) (j : Fin p) : Module.End K (Fin (dimOf S₀ j) → K) :=
    if hj : j ∈ S₀.1 then 1
    else (LinearEquiv.funCongrLeft K K
        (finCongr (show dimOf S₀ j = q - 1 by simp [dimOf, hj]))).conj
      (jordanBlock K (q - 1))
  let Aop (S₀ : MidSub) (t : Fin p) : Module.End K (DPi S₀) :=
    dCoordAct (dimOf S₀) (jOf t) (gOrb S₀ (jOf t))
  -- Check `eMid` intertwines `Xmid` and `u'mid` with the orbit-diagonal twisted cyclic operators.
  have hhOrb_single : ∀ (S₀ : MidSub) (j : Fin p) (x y : Fin (dimOf S₀ j)),
      hOrb S₀ j (Pi.single x 1) y = h₀ (Pi.single (liftCoord S₀ j x) 1) (liftCoord S₀ j y) := by
    intro S₀ j x y
    dsimp only [hOrb, liftCoord, toE, toT]
    by_cases hj : j ∈ S₀.1
    · simp only [hj, ↓reduceDIte]
      rw [hh0_single_E]
      simp only [eq_true (htoE_mem _), ↓reduceDIte, hfromE_toE]
      have hdim : dimOf S₀ j = 2 := by simp [dimOf, hj]
      change jordanBlock K 2
        (fun b ↦ (Pi.single x (1 : K) : Fin (dimOf S₀ j) → K) ⟨b.1, by omega⟩)
        ⟨y.1, by omega⟩ = _
      have hsing : (fun b : Fin 2 ↦
            (Pi.single x (1 : K) : Fin (dimOf S₀ j) → K) ⟨b.1, by omega⟩) =
          Pi.single (⟨x.1, by omega⟩ : Fin 2) 1 := by
        funext b; rw [Pi.single_apply, Pi.single_apply]
        congr 1; exact propext (by simp only [Fin.ext_iff])
      rw [hsing]
    · simp only [hj, ↓reduceDIte, Module.End.one_apply]
      rw [hh0_single_T, Pi.single_apply]
      have hd : dimOf S₀ j = q - 1 := by simp only [dimOf, hj, ↓reduceIte]
      have hxlt : x.1 < q - 1 := by have := x.2; omega
      have hylt : y.1 < q - 1 := by have := y.2; omega
      have hiff : y = x ↔ lowerToT hq_ge ⟨x.1, hxlt⟩ = lowerToT hq_ge ⟨y.1, hylt⟩ := by
        simp only [Fin.ext_iff, lowerToT]; omega
      simp only [hiff]
  have hgOrb_single : ∀ (S₀ : MidSub) (j : Fin p) (x y : Fin (dimOf S₀ j)),
      gOrb S₀ j (Pi.single x 1) y =
        (1 + bOp K hq_ge) (Pi.single (liftCoord S₀ j x) 1) (liftCoord S₀ j y) := by
    intro S₀ j x y
    dsimp only [gOrb, liftCoord, toT, toE]
    by_cases hj : j ∈ S₀.1
    · simp only [hj, ↓reduceDIte, Module.End.one_apply]
      rw [h1b_single_E, Pi.single_apply]
      have hd : dimOf S₀ j = 2 := by simp only [dimOf, hj, ↓reduceIte]
      have hxlt : x.1 < 2 := by have := x.2; omega
      have hylt : y.1 < 2 := by have := y.2; omega
      have hiff : y = x ↔ lowerToE hq_ge ⟨x.1, hxlt⟩ = lowerToE hq_ge ⟨y.1, hylt⟩ := by
        constructor
        · intro h; subst h; rfl
        · intro h
          have h1 := congrArg (@lowerFromE q) h
          rw [hfromE_toE, hfromE_toE] at h1
          exact Fin.ext (congrArg Fin.val h1).symm
      simp only [hiff]
    · simp only [hj, ↓reduceDIte]
      rw [h1b_single_T]
      have hd : dimOf S₀ j = q - 1 := by simp only [dimOf, hj, ↓reduceIte]
      have hxlt : x.1 < q - 1 := by have := x.2; omega
      have hcond : 1 ≤ (lowerToT hq_ge ⟨x.1, hxlt⟩).1 ∧ (lowerToT hq_ge ⟨x.1, hxlt⟩).1 < p ^ i := by
        dsimp [lowerToT]; omega
      simp only [eq_true hcond, ↓reduceDIte]
      have hdim : dimOf S₀ j = q - 1 := hd
      change jordanBlock K (q - 1)
        (fun b ↦ (Pi.single x (1 : K) : Fin (dimOf S₀ j) → K) ⟨b.1, by omega⟩)
        ⟨y.1, by omega⟩ = _
      have hsing : (fun b : Fin (q - 1) ↦
            (Pi.single x (1 : K) : Fin (dimOf S₀ j) → K) ⟨b.1, by omega⟩) =
          Pi.single (⟨(lowerToT hq_ge ⟨x.1, hxlt⟩).1 - 1, by omega⟩ : Fin (q - 1)) 1 := by
        funext b; rw [Pi.single_apply, Pi.single_apply]
        congr 1; exact propext (by simp only [Fin.ext_iff]; omega)
      rw [hsing]
  have heMid_X : ∀ v, eMid (Xmid v) =
      LinearMap.piMap (fun o : Orb ↦ LinearMap.piMap (fun _ : Fin p ↦ Dorb o.out)) (eMid v) := by
    intro v; funext o t β
    dsimp only [eMid, Xmid, Dorb, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_piMap, Pi.map_apply, LinearMap.comp_apply, resMid, lowerResMid]
    rw [hX_eq, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.sub_apply]
    have h1 : extMid v (sigmaToIdx ⟨o, t, β⟩).1 = v (sigmaToIdx ⟨o, t, β⟩) := by
      simp only [extMid, lowerExtMid, LinearMap.coe_mk, AddHom.coe_mk,
        eq_true (sigmaToIdx ⟨o, t, β⟩).2, ↓reduceDIte]
      exact congrArg v (Subtype.ext rfl)
    rw [h1]; congr 1
    have hstep : ∀ (S : Finset (Fin p)) (γ : ∀ j : Fin p, Fin (dimOf o.out j)),
        (S.map (σ ^ t.1).toEmbedding).noncommProd (fun i : Fin p ↦ coordAct i h₀)
            (coordAct_pairwise h₀ _) (extMid v) (sigmaToIdx ⟨o, t, γ⟩).1 =
          S.noncommProd (fun j : Fin p ↦ dCoordAct (dimOf o.out) j (hOrb o.out j))
            (dCoordAct_pairwise' _ _ S) (eMid v o t) γ := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        intro γ
        change extMid v (sigmaToIdx ⟨o, t, γ⟩).1 = v (sigmaToIdx ⟨o, t, γ⟩)
        simp only [extMid, lowerExtMid, LinearMap.coe_mk, AddHom.coe_mk,
          eq_true (sigmaToIdx ⟨o, t, γ⟩).2, ↓reduceDIte]
        exact congrArg v (Subtype.ext rfl)
      | cons j S hj ih =>
        intro γ
        rw [Finset.map_cons, Finset.noncommProd_cons, Finset.noncommProd_cons,
          Module.End.mul_apply, Module.End.mul_apply]
        change (∑ y : Fin (q + 1),
            h₀ (Pi.single y 1) ((sigmaToIdx ⟨o, t, γ⟩).1 ((σ ^ t.1).toEmbedding j)) *
              (S.map (σ ^ t.1).toEmbedding).noncommProd (fun i : Fin p ↦ coordAct i h₀)
                (coordAct_pairwise h₀ _) (extMid v)
                (Function.update (sigmaToIdx ⟨o, t, γ⟩).1 ((σ ^ t.1).toEmbedding j) y)) =
          ∑ x : Fin (dimOf o.out j),
            hOrb o.out j (Pi.single x 1) (γ j) *
              S.noncommProd (fun l : Fin p ↦ dCoordAct (dimOf o.out) l (hOrb o.out l))
                (dCoordAct_pairwise' _ _ S) (eMid v o t) (Function.update γ j x)
        have hcond_eq : ∀ y : Fin (q + 1),
            h₀ (Pi.single y 1) (liftCoord o.out j (γ j)) ≠ 0 →
              ((y.1 = 0 ∨ y.1 = q) ↔ j ∈ o.out.1) := fun y hne ↦ by
          by_cases hjS : j ∈ o.out.1
          · simp only [hjS, iff_true]
            by_contra hnot
            dsimp only [liftCoord] at hne
            simp only [hjS, ↓reduceDIte] at hne
            rw [hh0_single_E] at hne
            change ¬ (y.1 = 0 ∨ y.1 = p ^ i) at hnot
            simp only [eq_false hnot, ↓reduceDIte] at hne
            exact hne rfl
          · simp only [hjS, iff_false]
            intro hy
            dsimp only [liftCoord] at hne
            simp only [hjS, ↓reduceDIte] at hne
            rw [hh0_single_T] at hne
            have hd : dimOf o.out j = q - 1 := by simp only [dimOf, hjS, ↓reduceIte]
            have hγlt : (γ j).1 < q - 1 := by have := (γ j).2; omega
            have hne' : y ≠ lowerToT hq_ge ⟨(γ j).1, hγlt⟩ := fun h ↦ htoT_not _ (h ▸ hy)
            exact hne (by simp only [hne', ↓reduceIte])
        rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun y : Fin (q + 1) ↦ (y.1 = 0 ∨ y.1 = q) ↔ j ∈ o.out.1))]
        · symm
          refine Finset.sum_bij (fun x _ ↦ liftCoord o.out j x) ?_ ?_ ?_ ?_
          · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlift_mem o.out j x⟩
          · intro x₁ _ x₂ _ hEq
            have h1 : ∀ y (h : liftCoord o.out j x₁ = y),
                dropCoord o.out j (liftCoord o.out j x₁) (hlift_mem o.out j x₁) =
                  dropCoord o.out j y (h ▸ hlift_mem o.out j x₁) := by rintro _ rfl; rfl
            have h2 := h1 (liftCoord o.out j x₂) hEq
            rw [hdrop_lift o.out j x₁ (hlift_mem o.out j x₁),
              hdrop_lift o.out j x₂ (hEq ▸ hlift_mem o.out j x₁)] at h2
            exact h2
          · intro y hy
            have hiff := (Finset.mem_filter.mp hy).2
            exact ⟨dropCoord o.out j y hiff, Finset.mem_univ _, hlift_drop o.out j y hiff⟩
          · intro x _
            have hcoord0 : (sigmaToIdx ⟨o, t, γ⟩).1 ((σ ^ t.1).toEmbedding j) =
                liftCoord o.out j (γ j) := by
              change liftCoord o.out ((σ ^ t.1).symm ((σ ^ t.1) j))
                (γ ((σ ^ t.1).symm ((σ ^ t.1) j))) = liftCoord o.out j (γ j)
              rw [Equiv.symm_apply_apply]
            rw [hcoord0, hhOrb_single]
            congr 1
            have hupd : Function.update (sigmaToIdx ⟨o, t, γ⟩).1 ((σ ^ t.1).toEmbedding j)
                  (liftCoord o.out j x) =
                (sigmaToIdx ⟨o, t, Function.update γ j x⟩).1 := by
              funext i
              rw [Equiv.coe_toEmbedding]
              by_cases hi : i = (σ ^ t.1) j
              · subst hi
                rw [Function.update_self]
                change liftCoord o.out j x =
                  liftCoord o.out ((σ ^ t.1).symm ((σ ^ t.1) j))
                    (Function.update γ j x ((σ ^ t.1).symm ((σ ^ t.1) j)))
                have h1 : ∀ (a : Fin p) (ha : a = j),
                    liftCoord o.out j x = liftCoord o.out a (Function.update γ j x a) := by
                  rintro _ rfl; simp
                exact h1 _ (Equiv.symm_apply_apply _ _)
              · rw [Function.update_of_ne hi]
                have hne : (σ ^ t.1).symm i ≠ j := fun h ↦ hi (by rw [← h]; simp)
                change liftCoord o.out ((σ ^ t.1).symm i) (γ ((σ ^ t.1).symm i)) =
                  liftCoord o.out ((σ ^ t.1).symm i)
                    (Function.update γ j x ((σ ^ t.1).symm i))
                rw [Function.update_of_ne hne]
            rw [hupd, ← ih]
        · intro y _ hy
          have hnot : ¬ ((y.1 = 0 ∨ y.1 = q) ↔ j ∈ o.out.1) := fun h ↦
            hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
          have hcoord0 : (sigmaToIdx ⟨o, t, γ⟩).1 ((σ ^ t.1).toEmbedding j) =
              liftCoord o.out j (γ j) := by
            change liftCoord o.out ((σ ^ t.1).symm ((σ ^ t.1) j))
              (γ ((σ ^ t.1).symm ((σ ^ t.1) j))) = liftCoord o.out j (γ j)
            rw [Equiv.symm_apply_apply]
          rw [hcoord0]
          have h0 : h₀ (Pi.single y 1) (liftCoord o.out j (γ j)) = 0 := by
            by_contra hne; exact hnot (hcond_eq y hne)
          rw [h0, zero_mul]
    have hmap_univ : (Finset.univ : Finset (Fin p)).map (σ ^ t.1).toEmbedding = Finset.univ := by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨(σ ^ t.1).symm a, Equiv.apply_symm_apply _ _⟩
    have hfin := hstep Finset.univ β
    rwa [Finset.noncommProd_congr hmap_univ (fun _ _ ↦ rfl) _] at hfin
  have heMid_u' : ∀ v, eMid (u'mid v) =
      LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop o.out)) (eMid v) := by
    intro v; funext o t β
    let S₀ := o.out
    let tPrev : Fin p := if h : t.1 = 0 then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      else ⟨t.1 - 1, by omega⟩
    have hσ_prev : σ * (σ ^ tPrev.1) = σ ^ t.1 := by
      rw [← pow_succ']
      by_cases ht0 : t.1 = 0
      · simp only [tPrev, ht0, ↓reduceDIte]
        rw [Nat.sub_add_cancel hp.one_le, cycPerm_pow_self, pow_zero]
      · simp only [tPrev, ht0, ↓reduceDIte]
        rw [Nat.sub_add_cancel (by omega)]
    have hσ_symm_step : ∀ i : Fin p, (σ ^ t.1).symm (σ i) = (σ ^ tPrev.1).symm i := fun i ↦ by
      apply (σ ^ t.1).injective
      rw [Equiv.apply_symm_apply, ← hσ_prev, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have hrhs_eq :
        twistedCyclicOp K p (Aop S₀) (eMid v o) t β = Aop S₀ t (eMid v o tPrev) β := by
      dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ht0 : t.1 = 0 <;> simp only [tPrev, ht0, ↓reduceDIte]
    change u' (extMid v) (sigmaToIdx ⟨o, t, β⟩).1 =
      twistedCyclicOp K p (Aop S₀) (eMid v o) t β
    rw [hrhs_eq, hu'_eq]
    dsimp only [tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, Aop, dCoordAct,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hcond_eq : ∀ y : Fin (q + 1),
        (1 + bOp K hq_ge) (Pi.single y 1) (liftCoord S₀ (jOf t) (β (jOf t))) ≠ 0 →
          ((y.1 = 0 ∨ y.1 = q) ↔ jOf t ∈ S₀.1) := fun y hne ↦ by
      by_cases hjS : jOf t ∈ S₀.1
      · simp only [hjS, iff_true]
        dsimp only [liftCoord] at hne
        simp only [hjS, ↓reduceDIte] at hne
        rw [h1b_single_E] at hne
        have hd : dimOf S₀ (jOf t) = 2 := by simp only [dimOf, hjS, ↓reduceIte]
        have hβlt : (β (jOf t)).1 < 2 := by
          have h := (β (jOf t)).2; change (β (jOf t)).1 < dimOf S₀ (jOf t) at h; omega
        by_cases hy : y = lowerToE hq_ge ⟨(β (jOf t)).1, hβlt⟩
        · rw [hy]; exact htoE_mem _
        · exact absurd (by simp only [hy, ↓reduceIte]) hne
      · simp only [hjS, iff_false]
        intro hy
        dsimp only [liftCoord] at hne
        simp only [hjS, ↓reduceDIte] at hne
        rw [h1b_single_T] at hne
        have hnot : ¬ (1 ≤ y.1 ∧ y.1 < p ^ i) := by omega
        exact hne (by simp only [eq_false hnot, ↓reduceDIte])
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun y : Fin (q + 1) ↦ (y.1 = 0 ∨ y.1 = q) ↔ jOf t ∈ S₀.1))]
    · symm
      refine Finset.sum_bij (fun x _ ↦ liftCoord S₀ (jOf t) x) ?_ ?_ ?_ ?_
      · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlift_mem S₀ (jOf t) x⟩
      · intro x₁ _ x₂ _ hEq
        have h1 : ∀ y (h : liftCoord S₀ (jOf t) x₁ = y),
            dropCoord S₀ (jOf t) (liftCoord S₀ (jOf t) x₁) (hlift_mem S₀ (jOf t) x₁) =
              dropCoord S₀ (jOf t) y (h ▸ hlift_mem S₀ (jOf t) x₁) := by rintro _ rfl; rfl
        have h2 := h1 (liftCoord S₀ (jOf t) x₂) hEq
        rw [hdrop_lift S₀ (jOf t) x₁ (hlift_mem S₀ (jOf t) x₁),
          hdrop_lift S₀ (jOf t) x₂ (hEq ▸ hlift_mem S₀ (jOf t) x₁)] at h2
        exact h2
      · intro y hy
        have hiff := (Finset.mem_filter.mp hy).2
        exact ⟨dropCoord S₀ (jOf t) y hiff, Finset.mem_univ _, hlift_drop S₀ (jOf t) y hiff⟩
      · intro x _
        have hcoord0 : (sigmaToIdx ⟨o, t, β⟩).1 ⟨0, hp.pos⟩ =
            liftCoord S₀ (jOf t) (β (jOf t)) := rfl
        rw [hcoord0, hgOrb_single]
        congr 1
        have hupd : Function.update (sigmaToIdx ⟨o, t, β⟩).1 ⟨0, hp.pos⟩
              (liftCoord S₀ (jOf t) x) ∘ σ =
            (sigmaToIdx ⟨o, tPrev, Function.update β (jOf t) x⟩).1 := by
          funext i
          by_cases hσ0 : σ i = ⟨0, hp.pos⟩
          · simp only [Function.comp_apply, hσ0, Function.update_self, sigmaToIdx]
            have hprev_eq : (σ ^ tPrev.1).symm i = jOf t := by
              rw [← hσ_symm_step, hσ0]
            have h1 : ∀ (a : Fin p) (ha : a = jOf t),
                liftCoord S₀ (jOf t) x = liftCoord S₀ a (Function.update β (jOf t) x a) := by
              rintro _ rfl; simp
            exact h1 _ hprev_eq
          · simp only [Function.comp_apply, Function.update_of_ne hσ0, sigmaToIdx]
            have hprev_ne : (σ ^ tPrev.1).symm i ≠ jOf t := by
              rw [← hσ_symm_step]
              exact fun h ↦ hσ0 ((σ ^ t.1).symm.injective h)
            rw [Function.update_of_ne hprev_ne, hσ_symm_step]
        rw [hupd]
        change v (sigmaToIdx ⟨o, tPrev, Function.update β (jOf t) x⟩) =
          extMid v (sigmaToIdx ⟨o, tPrev, Function.update β (jOf t) x⟩).1
        simp only [extMid, lowerExtMid, LinearMap.coe_mk, AddHom.coe_mk,
          eq_true (sigmaToIdx ⟨o, tPrev, Function.update β (jOf t) x⟩).2, ↓reduceDIte]
        exact congrArg v (Subtype.ext rfl)
    · intro y _ hy
      have hnot : ¬ ((y.1 = 0 ∨ y.1 = q) ↔ jOf t ∈ S₀.1) := fun h ↦
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      have hcoord0 : (sigmaToIdx ⟨o, t, β⟩).1 ⟨0, hp.pos⟩ =
          liftCoord S₀ (jOf t) (β (jOf t)) := rfl
      rw [hcoord0]
      have h0 : (1 + bOp K hq_ge) (Pi.single y 1) (liftCoord S₀ (jOf t) (β (jOf t))) = 0 := by
        by_contra hne; exact hnot (hcond_eq y hne)
      rw [h0, zero_mul]
  -- Kill every orbit via `twistedCyclicOp_conj_cyclicIndOp` and `inIp_of_cyclic_pieces`.
  have hcomm_orb : ∀ o : Orb, ∀ t : Fin p, Commute (Dorb o.out) (Aop o.out t) := fun o t ↦ by
    dsimp only [Dorb, Aop]
    refine (Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_).symm.sub_left (Commute.one_left _)
    by_cases hj : j = jOf t
    · subst hj
      rw [Commute, SemiconjBy, ← dCoordAct_mul, ← dCoordAct_mul]
      congr 1; dsimp only [hOrb, gOrb]
      by_cases hm : jOf t ∈ o.out.1 <;> simp [hm]
    · exact dCoordAct_comm (dimOf o.out) (Ne.symm hj) (gOrb o.out (jOf t)) (hOrb o.out j)
  have hcomm_tw : ∀ o : Orb,
      Commute (LinearMap.piMap (fun _ : Fin p ↦ Dorb o.out))
        (twistedCyclicOp K p (Aop o.out)) := fun o ↦ by
    rw [Commute, SemiconjBy]; refine LinearMap.ext fun w ↦ funext fun t ↦ ?_
    simp only [Module.End.mul_apply, LinearMap.coe_piMap, Pi.map_apply, twistedCyclicOp,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceDIte]
      simpa [Module.End.mul_apply] using LinearMap.congr_fun (hcomm_orb o t).eq _
    · simp only [ht0, ↓reduceDIte]
      simpa [Module.End.mul_apply] using LinearMap.congr_fun (hcomm_orb o t).eq _
  have hcomm_all : Commute
      (LinearMap.piMap (fun o : Orb ↦ LinearMap.piMap (fun _ : Fin p ↦ Dorb o.out)))
      (LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop o.out))) := by
    rw [Commute, SemiconjBy]; refine LinearMap.ext fun w ↦ funext fun o ↦ ?_
    simpa [Module.End.mul_apply] using LinearMap.congr_fun (hcomm_tw o).eq (w o)
  have : DecidableRel rel.r := Classical.decRel _
  have : Fintype Orb := Quotient.fintype rel
  change blockCount (bottomLayerMap Xmid u'mid hcommMid k) c = 0
  rw [blockCount_bottomLayerMap_conj hcommMid hcomm_all eMid heMid_X heMid_u' k c,
    blockCount_bottomLayerMap_piMap hcomm_tw]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  let B (t : Fin p) : Module.End K (BottomLayer (Dorb o.out) k) :=
    bottomLayerMap (Dorb o.out) (Aop o.out t) (hcomm_orb o t) k
  rw [blockCount_conj' _ _ (bottomLayerPiConstEquiv p (Dorb o.out) k)
      (bottomLayerPiConstEquiv_twisted p (Dorb o.out) (Aop o.out) (hcomm_orb o) k) c]
  have hA_pow_q : ∀ t : Fin p, Aop o.out t ^ q = 1 := fun t ↦ by
    dsimp only [Aop]; rw [← dCoordAct_pow]
    have hgq : gOrb o.out (jOf t) ^ q = 1 := by
      dsimp only [gOrb]
      by_cases hm : jOf t ∈ o.out.1
      · simp [hm]
      · simp only [hm, ↓reduceDIte]
        have hJq1 : jordanBlock K (q - 1) ^ q = 1 := by
          have hsh : shift K (q - 1) ^ q = 0 := by
            have hexp : shift K (q - 1) ^ q = shift K (q - 1) ^ ((q - 1) + 1) :=
              congrArg _ (by omega)
            rw [hexp, pow_succ, shift_pow_self, zero_mul]
          have h := sub_one_pow_prime_pow p (jordanBlock K (q - 1)) i
          rw [jordanBlock_sub_one] at h
          change shift K (q - 1) ^ q = jordanBlock K (q - 1) ^ q - 1 at h
          rw [hsh] at h
          exact sub_eq_zero.mp h.symm
        let eC : (Fin (q - 1) → K) ≃ₗ[K] (Fin (dimOf o.out (jOf t)) → K) :=
          LinearEquiv.funCongrLeft K K
            (finCongr (show dimOf o.out (jOf t) = q - 1 by simp [dimOf, hm]))
        have hconj_pow : ∀ m : ℕ, eC.conj (jordanBlock K (q - 1)) ^ m =
            eC.conj (jordanBlock K (q - 1) ^ m) := by
          intro m; induction m with
          | zero =>
            refine LinearMap.ext fun w ↦ ?_
            simp [LinearEquiv.conj_apply]
          | succ m ih =>
            refine LinearMap.ext fun w ↦ ?_
            rw [pow_succ', Module.End.mul_apply, ih, LinearEquiv.conj_apply,
              LinearEquiv.conj_apply, LinearEquiv.conj_apply]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eC.symm_apply_apply]
            rw [← Module.End.mul_apply, ← pow_succ']
        change eC.conj (jordanBlock K (q - 1)) ^ q = 1
        rw [hconj_pow, hJq1]
        refine LinearMap.ext fun w ↦ by simp [LinearEquiv.conj_apply]
    rw [hgq, dCoordAct_one]
  have hB_pow : ∀ (t : Fin p) (m : ℕ),
      B t ^ m = bottomLayerMap (Dorb o.out) (Aop o.out t ^ m)
        ((hcomm_orb o t).pow_right m) k := fun t m ↦ by
    induction m with
    | zero =>
      refine LinearMap.ext fun z ↦ ?_
      induction z using Submodule.Quotient.induction_on with | H v => rfl
    | succ m ih =>
      refine LinearMap.ext fun z ↦ ?_
      rw [pow_succ', Module.End.mul_apply, ih]
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        simp only [B, bottomLayerMap_mkQ]
        congr 1; apply Subtype.ext
        change Aop o.out t ((Aop o.out t ^ m) v.1) = (Aop o.out t ^ (m + 1)) v.1
        rw [pow_succ', Module.End.mul_apply]
  have hB_pow_q : ∀ t : Fin p, B t ^ q = 1 := fun t ↦ by
    rw [hB_pow t q]
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      simp only [bottomLayerMap_mkQ, hA_pow_q t, Module.End.one_apply]
  have hB_AI : ∀ t : Fin p, B t * B t ^ (q - 1) = 1 := fun t ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hq_pos, hB_pow_q t]
  have hB_IA : ∀ t : Fin p, B t ^ (q - 1) * B t = 1 := fun t ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hq_pos, hB_pow_q t]
  have hB_comm : ∀ t₁ t₂ : Fin p, Commute (B t₁) (B t₂) := fun t₁ t₂ ↦ by
    have hA_comm : Commute (Aop o.out t₁) (Aop o.out t₂) := by
      by_cases h : t₁ = t₂
      · subst h; rfl
      · have hjne : jOf t₁ ≠ jOf t₂ := fun hEq ↦ by
          have h1 : (σ ^ t₁.1) (jOf t₁) = ⟨0, hp.pos⟩ := Equiv.apply_symm_apply _ _
          have h2 : (σ ^ t₂.1) (jOf t₂) = ⟨0, hp.pos⟩ := Equiv.apply_symm_apply _ _
          have hval1 : ((jOf t₁).1 + t₁.1) % p = 0 := by
            rw [← cycPerm_pow]; exact congrArg Fin.val h1
          have hval2 : ((jOf t₂).1 + t₂.1) % p = 0 := by
            rw [← cycPerm_pow]; exact congrArg Fin.val h2
          rw [hEq] at hval1
          have hz : (t₁.1 : ZMod p) = (t₂.1 : ZMod p) := by
            have hz1 : (((jOf t₂).1 + t₁.1 : ℕ) : ZMod p) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hval1
            have hz2 : (((jOf t₂).1 + t₂.1 : ℕ) : ZMod p) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hval2
            push_cast at hz1 hz2
            exact add_left_cancel (hz1.trans hz2.symm)
          have hmod : t₁.1 % p = t₂.1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
          rw [Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] at hmod
          exact h (Fin.ext hmod)
        exact dCoordAct_comm (dimOf o.out) hjne _ _
    rw [Commute, SemiconjBy]; refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      simp only [Module.End.mul_apply, B, bottomLayerMap_mkQ]
      congr 1; exact Subtype.ext (by
        simpa [Module.End.mul_apply] using LinearMap.congr_fun hA_comm.eq v.1)
  obtain ⟨eS, heS⟩ := twistedCyclicOp_conj_cyclicIndOp p B (fun t ↦ B t ^ (q - 1)) hB_AI hB_IA
  let H := B ⟨0, hp.pos⟩ * prefixProd B (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)
  have hH_nil : (H - 1) ^ q = 0 := by
    have hHp : H ^ q = 1 := by
      dsimp only [H]
      rw [prefixProd_eq_noncommProd B hB_comm]
      exact (noncommProd_pow _ _ _ q).trans (noncommProd_eq_one _ _ _ fun t _ ↦ hB_pow_q t)
    have h := sub_one_pow_prime_pow p H i
    rw [hHp, sub_self] at h
    exact h
  exact inIp_of_cyclic_pieces p ⟨q, hH_nil⟩ eS heS c hc

/-- **Theorem T, Lower Layers (§3.3)** (`results/half-spin-oddp-tx-proof.md` §3.3, `2d094b2`,
independently refereed in `results/half-spin-oddp-tx-referee.md` §4.3, `87c68b4`):
for odd prime `p`, `CharP K p`, `q = p ^ i` (`i ≥ 1`), and `1 ≤ k ≤ p - 1`,
`F_k(tenOp K p (jordanBlock K (q + 1)))` has non-`p`-divisible block counts:
- `k = 1`: `J_{p * q - 1}` (from `Q_empty` via `tenHeller_J_sub_one`)
- `k = p - 1`: `J_{p - 2}` (from `Q_univ` via `lemmaZ` + `tenOp_jordanBlock_two_sameModIp`)
- `2 ≤ k ≤ p - 2`: `0` (mod `I_p`, since `Q_mid` orbits are in `I_p`). -/
theorem theoremT_lower_layers_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (c : ℕ) (hc : ¬ p ∣ c) :
    let q := p ^ i
    let u := tenOp K p (jordanBlock K (q + 1))
    let X := u ^ (p * q) - 1
    blockCount (bottomLayerMap X u (commute_pow_sub_one u (p * q)) k) c =
      (if k = 1 then blockCount (jordanBlock K (p * q - 1)) c else 0) +
      (if k = p - 1 then blockCount (jordanBlock K (p - 2)) c else 0) := by
  intro q u X
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq_ge : 3 ≤ q := le_trans hp3 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi)
  have hq_pos : 0 < q := by omega
  let σ := cycPerm p hp.pos
  -- 1. Express `X = ∏_j coordAct j h₀ - 1`, where `h₀ = 1 + shift K (q + 1) ^ q = J_{q+1}^q`.
  let h₀ : Module.End K (Fin (q + 1) → K) := jordanBlock K (q + 1) ^ q
  have hh₀_eq : h₀ = 1 + shift K (q + 1) ^ q := by
    have h := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
    rw [jordanBlock_sub_one] at h
    exact eq_add_of_sub_eq' h.symm
  have hh₀_apply : ∀ (v : Fin (q + 1) → K) (y : Fin (q + 1)),
      h₀ v y = if y.1 = 0 then v y + v ⟨q, by omega⟩ else v y := fun v y ↦ by
    rw [hh₀_eq]
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_pow_apply]
    by_cases hy0 : y.1 = 0
    · have hlt : y.1 + q < q + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      simp only [hy0, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · have hlt : ¬ (y.1 + q < q + 1) := by omega
      simp only [hlt, ↓reduceDIte, hy0, ↓reduceIte, add_zero]
  have hh₀_pow : h₀ ^ p = 1 := by
    have h1 : h₀ ^ p = jordanBlock K (q + 1) ^ (p * q) := by
      dsimp [h₀]; rw [← pow_mul, mul_comm]
    rw [h1]
    have h2 := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) (i + 1)
    rw [pow_succ', jordanBlock_sub_one] at h2
    have hsh : shift K (q + 1) ^ (p * q) = 0 := by
      have hle : q + 1 ≤ p * q := by nlinarith
      rw [show p * q = (q + 1) + (p * q - (q + 1)) by omega, pow_add, shift_pow_self, zero_mul]
    rw [hsh] at h2
    exact sub_eq_zero.mp h2.symm
  have hX_eq : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
      (coordAct_pairwise h₀ Finset.univ) - 1 := by
    dsimp [X]; congr 1
    rw [pow_mul, tenOp_pow_p]
    refine (noncommProd_pow _ _ _ _).trans (Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _)
    rw [← coordAct_pow]
  -- 2. Factor `aOp` through `j2Incl K` and `cOp` through `j2Proj K` to prove `F_k(u) = F_k(u')`.
  let embE : (Fin 2 → K) →ₗ[K] (Fin (q + 1) → K) :=
    { toFun := fun w y ↦ if y.1 = 0 then w 0 else if y.1 = q then w 1 else 0
      map_add' := fun _ _ ↦ funext fun y ↦ by
        by_cases h0 : y.1 = 0
        · simp only [Pi.add_apply, h0, ↓reduceIte]
        · simp only [Pi.add_apply, h0, ↓reduceIte]
          by_cases hq : y.1 = q <;> simp only [hq, ↓reduceIte, add_zero]
      map_smul' := fun _ _ ↦ funext fun y ↦ by
        by_cases h0 : y.1 = 0
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h0, ↓reduceIte]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h0, ↓reduceIte]
          by_cases hq : y.1 = q <;> simp only [hq, ↓reduceIte, mul_zero] }
  let proj1 : (Fin (q + 1) → K) →ₗ[K] (Fin 1 → K) :=
    { toFun := fun v _ ↦ v ⟨1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hembE : ∀ w, embE (jordanBlock K 2 w) = h₀ (embE w) := fun w ↦ funext fun y ↦ by
    rw [hh₀_apply]
    have hqne0 : (q : ℕ) ≠ 0 := by omega
    by_cases hy0 : y.1 = 0
    · simp only [embE, LinearMap.coe_mk, AddHom.coe_mk, hy0, ↓reduceIte, hqne0]
      simp [jordanBlock, shift]
    · simp only [embE, LinearMap.coe_mk, AddHom.coe_mk, hy0, ↓reduceIte]
      by_cases hyq : y.1 = q
      · simp only [hyq, ↓reduceIte]
        simp [jordanBlock, shift]
      · simp only [hyq, ↓reduceIte]
  have hproj1 : ∀ v, proj1 (h₀ v) = jordanBlock K 1 (proj1 v) := fun v ↦ funext fun t ↦ by
    fin_cases t
    simp only [proj1, LinearMap.coe_mk, AddHom.coe_mk, hh₀_apply, show (1 : ℕ) ≠ 0 by omega,
      ↓reduceIte, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift]
    simp
  have ha_fac : aOp K hq_ge = embE.comp ((j2Incl K).comp proj1) := by
    refine LinearMap.ext fun v ↦ funext fun y ↦ ?_
    simp only [aOp, embE, j2Incl, proj1, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hy0 : y.1 = 0
    · simp only [hy0, ↓reduceIte]; rfl
    · by_cases hyq : y.1 = q
      · simp only [hyq, ↓reduceIte]; rfl
      · simp only [hy0, hyq, ↓reduceIte]
  let projE : (Fin (q + 1) → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ ![v ⟨0, by omega⟩, v ⟨q, by omega⟩]
      map_add' := fun _ _ ↦ by funext t; fin_cases t <;> simp
      map_smul' := fun _ _ ↦ by funext t; fin_cases t <;> simp }
  let embLast : (Fin 1 → K) →ₗ[K] (Fin (q + 1) → K) :=
    { toFun := fun w y ↦ if y.1 = q - 1 then w 0 else 0
      map_add' := fun _ _ ↦ funext fun y ↦ by
        by_cases h : y.1 = q - 1 <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]
      map_smul' := fun _ _ ↦ funext fun y ↦ by
        by_cases h : y.1 = q - 1 <;>
          simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply] }
  have hprojE : ∀ v, projE (h₀ v) = jordanBlock K 2 (projE v) := fun v ↦ by
    funext t; fin_cases t
    · simp only [projE, LinearMap.coe_mk, AddHom.coe_mk, hh₀_apply,
        ↓reduceIte, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift]
      simp
    · simp only [projE, LinearMap.coe_mk, AddHom.coe_mk, hh₀_apply,
        show (q : ℕ) ≠ 0 by omega, ↓reduceIte, jordanBlock, LinearMap.add_apply,
        Module.End.one_apply, shift]
      simp
  have hembLast : ∀ w, embLast (jordanBlock K 1 w) = h₀ (embLast w) := fun w ↦ funext fun y ↦ by
    rw [hh₀_apply]
    have hqne : (q : ℕ) ≠ q - 1 := by omega
    have h0ne : (0 : ℕ) ≠ q - 1 := by omega
    by_cases hy0 : y.1 = 0
    · simp only [embLast, LinearMap.coe_mk, AddHom.coe_mk, hy0, h0ne, hqne, ↓reduceIte, add_zero]
    · simp only [embLast, LinearMap.coe_mk, AddHom.coe_mk, hy0, ↓reduceIte]
      by_cases hyl : y.1 = q - 1
      · simp only [hyl, ↓reduceIte, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift]
        simp
      · simp only [hyl, ↓reduceIte]
  have hc_fac : cOp K hq_ge = embLast.comp ((j2Proj K).comp projE) := by
    refine LinearMap.ext fun v ↦ funext fun y ↦ ?_
    simp only [cOp, embLast, j2Proj, projE, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : y.1 = q - 1
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
  let u' : Module.End K ((Fin p → Fin (q + 1)) → K) := tenOp K p (1 + bOp K hq_ge)
  -- Check that `X` commutes with `cycShiftTuple`, `coordAct 0 aOp`, `coordAct 0 cOp`, and `u'`.
  have hcyc_comm_X : ∀ v, cycShiftTuple K p (Fin (q + 1)) (X v) =
      X (cycShiftTuple K p (Fin (q + 1)) v) := by
    have hcomm_prod : Commute (cycShiftTuple K p (Fin (q + 1)))
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
          (coordAct_pairwise h₀ Finset.univ)) := by
      rw [Commute, SemiconjBy]
      have hconj : ∀ (S : Finset (Fin p)),
          cycShiftTuple K p (Fin (q + 1)) *
            S.noncommProd (fun j : Fin p ↦ coordAct j h₀) (coordAct_pairwise h₀ S) =
          (S.map σ.toEmbedding).noncommProd (fun j : Fin p ↦ coordAct j h₀)
            (coordAct_pairwise h₀ _) * cycShiftTuple K p (Fin (q + 1)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons j S hj ih =>
          rw [Finset.map_cons, Finset.noncommProd_cons, Finset.noncommProd_cons, ← mul_assoc,
            cycShiftTuple_comm_coordAct, mul_assoc, ih, ← mul_assoc]
          rfl
      have hmap_univ : (Finset.univ : Finset (Fin p)).map σ.toEmbedding = Finset.univ := by
        ext a
        simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
        exact ⟨σ.symm a, Equiv.apply_symm_apply σ a⟩
      have h1 := hconj Finset.univ
      rwa [Finset.noncommProd_congr hmap_univ (fun _ _ ↦ rfl) _] at h1
    intro v
    rw [hX_eq]
    have h2 : Commute (cycShiftTuple K p (Fin (q + 1)))
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
          (coordAct_pairwise h₀ Finset.univ) - 1) :=
      hcomm_prod.sub_right (Commute.one_right _)
    simpa [Module.End.mul_apply] using LinearMap.congr_fun h2.eq v
  have ha_comm_X : ∀ v, coordAct ⟨0, hp.pos⟩ (aOp K hq_ge) (X v) =
      X (coordAct ⟨0, hp.pos⟩ (aOp K hq_ge) v) := by
    rw [hX_eq, ha_fac]
    have hφh : ∀ x, embE.comp ((j2Incl K).comp proj1) (h₀ x) =
        h₀ (embE.comp ((j2Incl K).comp proj1) x) := fun x ↦ by
      simp only [LinearMap.comp_apply, hproj1, j2Incl_intertwine, hembE]
    have hcomm0 : Commute (coordAct ⟨0, hp.pos⟩ (embE.comp ((j2Incl K).comp proj1)))
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
          (coordAct_pairwise h₀ Finset.univ)) := by
      refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hp.pos⟩
      · subst hj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
        congr 1; exact LinearMap.ext hφh
      · exact coordAct_comm (Ne.symm hj) _ h₀
    intro v
    simpa [Module.End.mul_apply] using
      LinearMap.congr_fun (hcomm0.sub_right (Commute.one_right _)).eq v
  have hc_comm_X : ∀ v, coordAct ⟨0, hp.pos⟩ (cOp K hq_ge) (X v) =
      X (coordAct ⟨0, hp.pos⟩ (cOp K hq_ge) v) := by
    rw [hX_eq, hc_fac]
    have hφh : ∀ x, embLast.comp ((j2Proj K).comp projE) (h₀ x) =
        h₀ (embLast.comp ((j2Proj K).comp projE) x) := fun x ↦ by
      simp only [LinearMap.comp_apply, hprojE, j2Proj_intertwine, hembLast]
    have hcomm0 : Commute (coordAct ⟨0, hp.pos⟩ (embLast.comp ((j2Proj K).comp projE)))
        (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀)
          (coordAct_pairwise h₀ Finset.univ)) := by
      refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hp.pos⟩
      · subst hj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]
        congr 1; exact LinearMap.ext hφh
      · exact coordAct_comm (Ne.symm hj) _ h₀
    intro v
    simpa [Module.End.mul_apply] using
      LinearMap.congr_fun (hcomm0.sub_right (Commute.one_right _)).eq v
  have hu_split : u = u' +
      (coordAct ⟨0, hp.pos⟩ (aOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1))) +
      (coordAct ⟨0, hp.pos⟩ (cOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1))) := by
    dsimp only [u, u', tenOp]
    rw [jordanBlock, shift_eq_aOp_add_bOp_add_cOp hq_ge]
    have hsum : (1 : Module.End K (Fin (q + 1) → K)) + (aOp K hq_ge + bOp K hq_ge + cOp K hq_ge) =
        (1 + bOp K hq_ge) + aOp K hq_ge + cOp K hq_ge := by abel
    rw [hsum, coordAct_add, coordAct_add, add_mul, add_mul]
    rfl
  have hu'_comm_X : Commute X u' := by
    have h1 : Commute X u := commute_pow_sub_one u (p * q)
    have h2 : Commute X
        ((coordAct ⟨0, hp.pos⟩ (aOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1)))) := by
      rw [Commute, SemiconjBy]; refine LinearMap.ext fun v ↦ ?_
      simp only [Module.End.mul_apply, LinearMap.comp_apply, ← hcyc_comm_X, ← ha_comm_X]
    have h3 : Commute X
        ((coordAct ⟨0, hp.pos⟩ (cOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1)))) := by
      rw [Commute, SemiconjBy]; refine LinearMap.ext fun v ↦ ?_
      simp only [Module.End.mul_apply, LinearMap.comp_apply, ← hcyc_comm_X, ← hc_comm_X]
    have hu'_eq : u' = u -
        (coordAct ⟨0, hp.pos⟩ (aOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1))) -
        (coordAct ⟨0, hp.pos⟩ (cOp K hq_ge)).comp (cycShiftTuple K p (Fin (q + 1))) := by
      rw [hu_split]; abel
    rw [hu'_eq]
    exact (h1.sub_right h2).sub_right h3
  have hFk_u_eq_u' : bottomLayerMap X u (commute_pow_sub_one u (p * q)) k =
      bottomLayerMap X u' hu'_comm_X k := by
    have ha_zero : bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (aOp K hq_ge)) ha_comm_X k = 0 := by
      have h0 := bottomLayerHom_coordAct_zero_eq_zero_of_j2Incl p hh₀_pow embE hembE proj1 hproj1
        hk1 hkp
      have hEq : ∀ (f₁ f₂ : Module.End K ((Fin p → Fin (q + 1)) → K))
          (D₁ D₂ : Module.End K ((Fin p → Fin (q + 1)) → K))
          (h₁ : ∀ v, f₁ (D₁ v) = D₁ (f₁ v)) (h₂ : ∀ v, f₂ (D₂ v) = D₂ (f₂ v)),
          D₁ = D₂ → f₁ = f₂ → bottomLayerHom D₁ D₁ f₁ h₁ k = 0 →
            bottomLayerHom D₂ D₂ f₂ h₂ k = 0 := by
        rintro f₁ _ D₁ _ h₁ h₂ rfl rfl hz; exact hz
      exact hEq _ _ _ _ _ _ hX_eq.symm (by rw [ha_fac]) h0
    have hc_zero : bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (cOp K hq_ge)) hc_comm_X k = 0 := by
      have h0 := bottomLayerHom_coordAct_zero_eq_zero_of_j2Proj p hh₀_pow embLast hembLast projE
        hprojE hk1 hkp
      have hEq : ∀ (f₁ f₂ : Module.End K ((Fin p → Fin (q + 1)) → K))
          (D₁ D₂ : Module.End K ((Fin p → Fin (q + 1)) → K))
          (h₁ : ∀ v, f₁ (D₁ v) = D₁ (f₁ v)) (h₂ : ∀ v, f₂ (D₂ v) = D₂ (f₂ v)),
          D₁ = D₂ → f₁ = f₂ → bottomLayerHom D₁ D₁ f₁ h₁ k = 0 →
            bottomLayerHom D₂ D₂ f₂ h₂ k = 0 := by
        rintro f₁ _ D₁ _ h₁ h₂ rfl rfl hz; exact hz
      exact hEq _ _ _ _ _ _ hX_eq.symm (by rw [hc_fac]) h0
    rw [← bottomLayerHom_eq_bottomLayerMap, ← bottomLayerHom_eq_bottomLayerMap]
    have hsplit_hom : bottomLayerHom X X u
          (fun v ↦ LinearMap.congr_fun (commute_pow_sub_one u (p * q)).eq.symm v) k =
        bottomLayerHom X X u'
          (fun v ↦ LinearMap.congr_fun hu'_comm_X.eq.symm v) k +
        (bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (aOp K hq_ge)) ha_comm_X k).comp
          (bottomLayerHom X X (cycShiftTuple K p (Fin (q + 1))) hcyc_comm_X k) +
        (bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (cOp K hq_ge)) hc_comm_X k).comp
          (bottomLayerHom X X (cycShiftTuple K p (Fin (q + 1))) hcyc_comm_X k) := by
      rw [bottomLayerHom_comp, bottomLayerHom_comp, ← bottomLayerHom_add, ← bottomLayerHom_add]
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      congr 1; exact Subtype.ext (LinearMap.congr_fun hu_split v.1)
    rw [hsplit_hom, ha_zero, hc_zero, LinearMap.zero_comp, add_zero, add_zero]
  rw [hFk_u_eq_u']
  -- 3. Decompose `((Fin p → Fin (q + 1)) → K)` into `Q_empty`, `Q_univ`, and `Q_mid` by `suppE`.
  let suppE := lowerSuppE p q
  let IdxMid := LowerIdxMid p q
  let toT := lowerToT hq_ge
  let toE := lowerToE hq_ge
  let fromE := @lowerFromE q
  have htoE_fromE : ∀ y : Fin (q + 1), (y.1 = 0 ∨ y.1 = q) → toE (fromE y) = y := fun y hy ↦ by
    rcases hy with h0 | hq
    · apply Fin.ext; simp only [toE, fromE, lowerToE, lowerFromE, h0, ↓reduceIte]
    · apply Fin.ext
      have hne0 : y.1 ≠ 0 := by omega
      simp only [toE, fromE, lowerToE, lowerFromE, hne0, ↓reduceIte]
      simp [hq]
  have hfromE_toE : ∀ b : Fin 2, fromE (toE b) = b := fun b ↦ by
    fin_cases b <;> simp [toE, fromE, lowerToE, lowerFromE, show (q : ℕ) ≠ 0 by omega]
  have htoE_mem : ∀ b : Fin 2, (toE b).1 = 0 ∨ (toE b).1 = q := fun b ↦ by
    fin_cases b <;> simp [toE, lowerToE]
  have htoT_not : ∀ t : Fin (q - 1), ¬ ((toT t).1 = 0 ∨ (toT t).1 = q) := fun t ↦ by
    dsimp [toT, lowerToT]; omega
  -- Explicit `(X, u')`-action formulas on coordinates.
  have h1b_apply : ∀ (v : Fin (q + 1) → K) (y : Fin (q + 1)),
      (1 + bOp K hq_ge) v y =
        if h : 1 ≤ y.1 ∧ y.1 + 1 < q then v y + v ⟨y.1 + 1, by omega⟩ else v y := fun v y ↦ by
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, bOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs <;> simp
  have h1b_single_T : ∀ (y : Fin (q + 1)) (z : Fin (q - 1)),
      (1 + bOp K hq_ge) (Pi.single y (1 : K)) (toT z) =
        if h : 1 ≤ y.1 ∧ y.1 < q then
          jordanBlock K (q - 1) (Pi.single ⟨y.1 - 1, by omega⟩ 1) z
        else 0 := fun y z ↦ by
    rw [h1b_apply]
    simp only [toT, jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    have hz1 : 1 ≤ z.1 + 1 := by omega
    by_cases hlt : z.1 + 1 < q - 1
    · have hlt2 : 1 ≤ z.1 + 1 ∧ z.1 + 1 + 1 < q := by omega
      simp only [eq_true hlt2, hlt, ↓reduceDIte, LinearMap.proj_apply]
      by_cases hy : 1 ≤ y.1 ∧ y.1 < q
      · simp only [eq_true hy, ↓reduceDIte]
        congr 1
        · rw [Pi.single_apply, Pi.single_apply]
          have hiff : (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) = y ↔
              z = ⟨y.1 - 1, by omega⟩ := by
            rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega
          simp only [hiff]
        · rw [Pi.single_apply, Pi.single_apply]
          have hiff : (⟨z.1 + 1 + 1, by omega⟩ : Fin (q + 1)) = y ↔
              (⟨z.1 + 1, hlt⟩ : Fin (q - 1)) = ⟨y.1 - 1, by omega⟩ := by
            rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega
          simp only [hiff]
      · simp only [eq_false hy, ↓reduceDIte]
        have hne1 : (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦
          hy (by have := congrArg Fin.val h; dsimp at this; omega)
        have hne2 : (⟨z.1 + 1 + 1, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦
          hy (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]
    · have hlt2 : ¬ (1 ≤ z.1 + 1 ∧ z.1 + 1 + 1 < q) := by omega
      simp only [eq_false hlt2, hlt, ↓reduceDIte, LinearMap.zero_apply, add_zero]
      by_cases hy : 1 ≤ y.1 ∧ y.1 < q
      · simp only [eq_true hy, ↓reduceDIte]
        rw [Pi.single_apply, Pi.single_apply]
        have hiff : (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) = y ↔ z = ⟨y.1 - 1, by omega⟩ := by
          rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega
        simp only [hiff]
      · simp only [eq_false hy, ↓reduceDIte]
        have hne1 : (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦
          hy (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne hne1]
  have h1b_single_E : ∀ (y : Fin (q + 1)) (b : Fin 2),
      (1 + bOp K hq_ge) (Pi.single y (1 : K)) (toE b) = if y = toE b then 1 else 0 := fun y b ↦ by
    rw [h1b_apply]
    have hnot : ¬ (1 ≤ (toE b).1 ∧ (toE b).1 + 1 < q) := by
      fin_cases b <;> simp [toE, lowerToE]
    simp only [eq_false hnot, ↓reduceDIte, Pi.single_apply, eq_comm]
  have hh0_single_T : ∀ (y : Fin (q + 1)) (z : Fin (q - 1)),
      h₀ (Pi.single y (1 : K)) (toT z) = if y = toT z then 1 else 0 := fun y z ↦ by
    rw [hh₀_apply]
    have hne0 : (toT z).1 ≠ 0 := by dsimp [toT, lowerToT]; omega
    simp only [hne0, ↓reduceIte, Pi.single_apply, eq_comm]
  have hh0_single_E : ∀ (y : Fin (q + 1)) (b : Fin 2),
      h₀ (Pi.single y (1 : K)) (toE b) =
        if h : y.1 = 0 ∨ y.1 = q then
          jordanBlock K 2 (Pi.single (fromE y) 1) b
        else 0 := fun y b ↦ by
    rw [hh₀_apply]
    have hqne0 : (q : ℕ) ≠ 0 := by omega
    have h0neq : (⟨0, by omega⟩ : Fin (q + 1)) ≠ ⟨q, by omega⟩ := fun h ↦
      hqne0 (congrArg Fin.val h).symm
    fin_cases b
    · simp only [toE, lowerToE, ↓reduceIte]
      by_cases hy : y.1 = 0 ∨ y.1 = q
      · simp only [eq_true hy, ↓reduceDIte]
        rcases hy with hy0 | hyq
        · have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
          rw [hy_eq]
          simp only [fromE, lowerFromE, ↓reduceIte, jordanBlock, LinearMap.add_apply,
            Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne h0neq.symm]
          change (1 : K) + 0 =
            1 + (Pi.single (⟨0, by decide⟩ : Fin 2) (1 : K) : Fin 2 → K) ⟨1, by decide⟩
          rw [Pi.single_eq_of_ne (by decide)]
        · have hy_eq : y = ⟨q, by omega⟩ := Fin.ext hyq
          rw [hy_eq]
          simp only [fromE, lowerFromE, hqne0, ↓reduceIte, jordanBlock, LinearMap.add_apply,
            Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne h0neq]
          change (0 : K) + 1 =
            (Pi.single (⟨1, by decide⟩ : Fin 2) (1 : K) : Fin 2 → K) ⟨0, by decide⟩ + 1
          rw [Pi.single_eq_of_ne (by decide)]
      · simp only [eq_false hy, ↓reduceDIte]
        have h1 : (⟨0, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦ hy (Or.inl (congrArg Fin.val h).symm)
        have h2 : (⟨q, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦ hy (Or.inr (congrArg Fin.val h).symm)
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
    · simp only [toE, lowerToE, one_ne_zero, ↓reduceIte, hqne0]
      by_cases hy : y.1 = 0 ∨ y.1 = q
      · simp only [eq_true hy, ↓reduceDIte]
        rcases hy with hy0 | hyq
        · have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
          rw [hy_eq]
          simp only [fromE, lowerFromE, ↓reduceIte, jordanBlock, LinearMap.add_apply,
            Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply,
            Pi.single_eq_of_ne h0neq.symm, show ¬ (1 + 1 < 2) by decide, ↓reduceDIte,
            LinearMap.zero_apply, add_zero]
          change (0 : K) =
            (Pi.single (⟨0, by decide⟩ : Fin 2) (1 : K) : Fin 2 → K) ⟨1, by decide⟩
          rw [Pi.single_eq_of_ne (by decide)]
        · have hy_eq : y = ⟨q, by omega⟩ := Fin.ext hyq
          rw [hy_eq]
          simp only [fromE, lowerFromE, hqne0, ↓reduceIte, jordanBlock, LinearMap.add_apply,
            Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply,
            Pi.single_eq_same, show ¬ (1 + 1 < 2) by decide, ↓reduceDIte,
            LinearMap.zero_apply, add_zero]
      · simp only [eq_false hy, ↓reduceDIte]
        have h2 : (⟨q, by omega⟩ : Fin (q + 1)) ≠ y := fun h ↦ hy (Or.inr (congrArg Fin.val h).symm)
        rw [Pi.single_eq_of_ne h2]
  -- Define `X_mid` and `u'_mid` on `IdxMid → K` by restricting `X` and `u'`.
  have hsupp_coord_h0 : ∀ (j : Fin p) (v : (Fin p → Fin (q + 1)) → K)
      (α : Fin p → Fin (q + 1)),
      (∀ β, suppE β = suppE α → v β = 0) → coordAct j h₀ v α = 0 := fun j v α hv ↦ by
    dsimp only [coordAct, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hαj : (α j).1 = 0 ∨ (α j).1 = q
    · have hto : α j = toE (fromE (α j)) := (htoE_fromE (α j) hαj).symm
      rw [hto, hh0_single_E]
      by_cases hy : y.1 = 0 ∨ y.1 = q
      · have hsame : suppE (Function.update α j y) = suppE α := by
          ext l; simp only [suppE, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlj : l = j
          · subst hlj; simp only [Function.update_self, eq_true hy, eq_true hαj]
          · rw [Function.update_of_ne hlj]
        rw [hv _ hsame, mul_zero]
      · simp only [eq_false hy, ↓reduceDIte, zero_mul]
    · have hlt : 1 ≤ (α j).1 ∧ (α j).1 < q := by have := (α j).2; omega
      have hto : α j = toT ⟨(α j).1 - 1, by omega⟩ := Fin.ext (by dsimp [toT]; omega)
      rw [hto, hh0_single_T]
      by_cases hy : y = α j
      · subst hy; rw [Function.update_eq_self, hv α rfl, mul_zero]
      · rw [← hto]; simp only [hy, ↓reduceIte, zero_mul]
  have hsupp_prod_h0 : ∀ (S : Finset (Fin p)) (v : (Fin p → Fin (q + 1)) → K)
      (α : Fin p → Fin (q + 1)),
      (∀ β, suppE β = suppE α → v β = 0) →
        S.noncommProd (fun j : Fin p ↦ coordAct j h₀) (coordAct_pairwise h₀ S) v α = 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro v α hv; exact hv α rfl
    | cons j S hj ih =>
      intro v α hv
      rw [Finset.noncommProd_cons, Module.End.mul_apply]
      exact hsupp_coord_h0 j _ α fun β hβ ↦ ih v β (fun γ hγ ↦ hv γ (hγ.trans hβ))
  have hsupp_X : ∀ (v : (Fin p → Fin (q + 1)) → K) (α : Fin p → Fin (q + 1)),
      (∀ β, suppE β = suppE α → v β = 0) → X v α = 0 := fun v α hv ↦ by
    rw [hX_eq, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply,
      hsupp_prod_h0 Finset.univ v α hv, hv α rfl, sub_self]
  have hsupp_u' : ∀ (v : (Fin p → Fin (q + 1)) → K) (α : Fin p → Fin (q + 1)),
      (∀ β, suppE β = (suppE α).map σ.symm.toEmbedding → v β = 0) → u' v α = 0 := fun v α hv ↦ by
    dsimp only [u', tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmap_supp : ∀ γ : Fin p → Fin (q + 1),
        suppE (γ ∘ σ) = (suppE γ).map σ.symm.toEmbedding := fun γ ↦ by
      ext l
      simp only [suppE, Finset.mem_filter, Finset.mem_univ, Finset.mem_map,
        Equiv.coe_toEmbedding, true_and, Function.comp_apply]
      constructor
      · intro h; exact ⟨σ l, h, Equiv.symm_apply_apply σ l⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    by_cases hα0 : (α ⟨0, hp.pos⟩).1 = 0 ∨ (α ⟨0, hp.pos⟩).1 = q
    · have hto : α ⟨0, hp.pos⟩ = toE (fromE (α ⟨0, hp.pos⟩)) := (htoE_fromE _ hα0).symm
      rw [hto, h1b_single_E, ← hto]
      by_cases hy : y = α ⟨0, hp.pos⟩
      · subst hy; rw [Function.update_eq_self, hv _ (hmap_supp α), mul_zero]
      · simp only [hy, ↓reduceIte, zero_mul]
    · have hlt1 : 1 ≤ (α ⟨0, hp.pos⟩).1 := by omega
      have hlt2 : (α ⟨0, hp.pos⟩).1 < q := by have := (α ⟨0, hp.pos⟩).2; omega
      have hto : α ⟨0, hp.pos⟩ = toT ⟨(α ⟨0, hp.pos⟩).1 - 1, by omega⟩ :=
        Fin.ext (by change (α ⟨0, hp.pos⟩).1 = ((α ⟨0, hp.pos⟩).1 - 1) + 1; omega)
      rw [hto, h1b_single_T]
      by_cases hy : 1 ≤ y.1 ∧ y.1 < q
      · have hsame : suppE (Function.update α ⟨0, hp.pos⟩ y) = suppE α := by
          ext l; simp only [suppE, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hl : l = ⟨0, hp.pos⟩
          · subst hl
            have hny : ¬ (y.1 = 0 ∨ y.1 = q) := by omega
            simp only [Function.update_self, eq_false hny, eq_false hα0]
          · rw [Function.update_of_ne hl]
        rw [hv _ (by rw [hmap_supp, hsame]), mul_zero]
      · simp only [eq_false hy, ↓reduceDIte, zero_mul]
  -- Define the 3-way linear equivalence `eSplit3` on `((Fin p → Fin (q + 1)) → K)`.
  let toEmpty : (Fin p → Fin (q - 1)) → (Fin p → Fin (q + 1)) := fun γ j ↦ toT (γ j)
  let toUniv : (Fin p → Fin 2) → (Fin p → Fin (q + 1)) := fun γ j ↦ toE (γ j)
  have hsupp_toEmpty : ∀ γ, suppE (toEmpty γ) = ∅ := fun γ ↦ by
    ext j
    simp only [suppE, Finset.mem_filter, Finset.mem_univ, true_and, toEmpty, Finset.notMem_empty,
      iff_false]
    exact htoT_not (γ j)
  have hsupp_toUniv : ∀ γ, suppE (toUniv γ) = Finset.univ := fun γ ↦ by
    ext j
    simp only [suppE, Finset.mem_filter, Finset.mem_univ, true_and, toUniv, iff_true]
    exact htoE_mem (γ j)
  let extMid := lowerExtMid K p q
  let resMid := lowerResMid K p q
  let Xmid : Module.End K (IdxMid → K) := resMid.comp (X.comp extMid)
  let u'mid : Module.End K (IdxMid → K) := resMid.comp (u'.comp extMid)
  let eSplit3 : ((Fin p → Fin (q + 1)) → K) ≃ₗ[K]
      (((Fin p → Fin (q - 1)) → K) × ((Fin p → Fin 2) → K)) × (IdxMid → K) :=
    { toFun := fun v ↦ ((fun γ ↦ v (toEmpty γ), fun γ ↦ v (toUniv γ)), resMid v)
      invFun := fun t α ↦
        if hE : suppE α = ∅ then
          t.1.1 fun j ↦ ⟨(α j).1 - 1, by
            have hnot : ¬ ((α j).1 = 0 ∨ (α j).1 = q) := fun h ↦ by
              have : j ∈ suppE α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hE] at this; exact Finset.notMem_empty j this
            have := (α j).2; omega⟩
        else if hU : suppE α = Finset.univ then
          t.1.2 fun j ↦ fromE (α j)
        else t.2 ⟨α, ⟨hE, hU⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by
        dsimp only
        by_cases hE : suppE α = ∅
        · simp only [hE, ↓reduceDIte]
          congr 1; funext j; apply Fin.ext
          have hnot : ¬ ((α j).1 = 0 ∨ (α j).1 = q) := fun h ↦ by
            have : j ∈ suppE α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hE] at this; exact Finset.notMem_empty j this
          dsimp [toEmpty, toT]; omega
        · simp only [hE, ↓reduceDIte]
          by_cases hU : suppE α = Finset.univ
          · simp only [hU, ↓reduceDIte]
            congr 1; funext j
            have hmem : (α j).1 = 0 ∨ (α j).1 = q :=
              (Finset.mem_filter.mp (show j ∈ suppE α by rw [hU]; exact Finset.mem_univ j)).2
            exact htoE_fromE (α j) hmem
          · simp only [hU, ↓reduceDIte, resMid, lowerResMid, LinearMap.coe_mk, AddHom.coe_mk]
      right_inv := fun ⟨⟨fE, fU⟩, fM⟩ ↦ by
        refine Prod.ext (Prod.ext (funext fun γ ↦ ?_) (funext fun γ ↦ ?_)) (funext fun x ↦ ?_)
        · simp only [hsupp_toEmpty, ↓reduceDIte]
          rfl
        · have hne : (Finset.univ : Finset (Fin p)) ≠ ∅ := Finset.univ_nonempty.ne_empty
          simp only [hsupp_toUniv, hne, ↓reduceDIte]
          congr 1; funext j; exact hfromE_toE (γ j)
        · simp only [resMid, lowerResMid, LinearMap.coe_mk, AddHom.coe_mk, suppE, x.2.1, x.2.2,
            ↓reduceDIte]
          exact congrArg fM (Subtype.ext rfl) }
  let u2 : Module.End K ((Fin p → Fin 2) → K) := tenOp K p (jordanBlock K 2)
  let X2 : Module.End K ((Fin p → Fin 2) → K) := u2 ^ p - 1
  have hX2_eq : X2 = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
      (coordAct_pairwise (jordanBlock K 2) Finset.univ) - 1 := by
    dsimp [X2, u2]; rw [tenOp_pow_p]
  -- Verify `eSplit3` intertwines `X` and `u'` with the 3-way product operators.
  have heSplit3_X : ∀ v, eSplit3 (X v) =
      LinearMap.prodMap (LinearMap.prodMap (0 : Module.End K ((Fin p → Fin (q - 1)) → K)) X2) Xmid
        (eSplit3 v) := fun v ↦ by
    refine Prod.ext (Prod.ext (funext fun γ ↦ ?_) (funext fun γ ↦ ?_)) (funext fun x ↦ ?_)
    · -- On `Q_empty`: `X v (toEmpty γ) = 0`.
      change X v (toEmpty γ) = 0
      rw [hX_eq, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply]
      have hprod_id : ∀ (S : Finset (Fin p)) (w : (Fin p → Fin (q + 1)) → K)
          (β : Fin p → Fin (q + 1)), suppE β = ∅ →
          S.noncommProd (fun j : Fin p ↦ coordAct j h₀) (coordAct_pairwise h₀ S) w β = w β := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro w β _; rfl
        | cons j S hj ih =>
          intro w β hβ
          rw [Finset.noncommProd_cons, Module.End.mul_apply]
          dsimp only [coordAct, LinearMap.coe_mk, AddHom.coe_mk]
          have hnot : ¬ ((β j).1 = 0 ∨ (β j).1 = q) := fun h ↦ by
            have : j ∈ suppE β := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hβ] at this; exact Finset.notMem_empty j this
          have hlt : 1 ≤ (β j).1 ∧ (β j).1 < q := by have := (β j).2; omega
          have hto : β j = toT ⟨(β j).1 - 1, by omega⟩ := Fin.ext (by dsimp [toT]; omega)
          rw [Finset.sum_eq_single (β j)]
          · rw [hto, hh0_single_T, ← hto]
            simp only [↓reduceIte, one_mul, Function.update_eq_self]
            exact ih w β hβ
          · intro y _ hy
            rw [hto, hh0_single_T, ← hto]
            simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hprod_id Finset.univ v (toEmpty γ) (hsupp_toEmpty γ), sub_self]
    · -- On `Q_univ`: `X v (toUniv γ) = X2 (fun δ ↦ v (toUniv δ)) γ`.
      change X v (toUniv γ) = X2 (fun δ ↦ v (toUniv δ)) γ
      rw [hX_eq, hX2_eq, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply,
        Module.End.one_apply, Pi.sub_apply, Pi.sub_apply]
      congr 1
      have hprod_E : ∀ (S : Finset (Fin p)) (δ : Fin p → Fin 2),
          S.noncommProd (fun j : Fin p ↦ coordAct j h₀) (coordAct_pairwise h₀ S) v (toUniv δ) =
            S.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2))
              (coordAct_pairwise (jordanBlock K 2) S) (fun η ↦ v (toUniv η)) δ := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro δ; rfl
        | cons j S hj ih =>
          intro δ
          rw [Finset.noncommProd_cons, Finset.noncommProd_cons, Module.End.mul_apply,
            Module.End.mul_apply]
          dsimp only [coordAct, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.filter fun y : Fin (q + 1) ↦ y.1 = 0 ∨ y.1 = q))]
          · symm
            refine Finset.sum_bij (fun b _ ↦ toE b) ?_ ?_ ?_ ?_
            · intro b _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, htoE_mem b⟩
            · intro b₁ _ b₂ _ hEq
              have := congrArg fromE hEq; rwa [hfromE_toE, hfromE_toE] at this
            · intro y hy
              exact ⟨fromE y, Finset.mem_univ _, htoE_fromE y (Finset.mem_filter.mp hy).2⟩
            · intro b _
              change jordanBlock K 2 (Pi.single b 1) (δ j) * _ =
                h₀ (Pi.single (toE b) 1) (toE (δ j)) * _
              rw [hh0_single_E]
              simp only [eq_true (htoE_mem b), ↓reduceDIte, hfromE_toE]
              congr 1
              have hupd : Function.update (toUniv δ) j (toE b) =
                  toUniv (Function.update δ j b) := by
                funext l
                by_cases hlj : l = j
                · subst hlj; simp [toUniv]
                · simp [Function.update_of_ne hlj, toUniv]
              rw [hupd]; exact (ih (Function.update δ j b)).symm
          · intro y _ hy
            have hnot : ¬ (y.1 = 0 ∨ y.1 = q) := fun h ↦
              hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
            change h₀ (Pi.single y 1) (toE (δ j)) * _ = 0
            rw [hh0_single_E]; simp only [eq_false hnot, ↓reduceDIte, zero_mul]
      exact hprod_E Finset.univ γ
    · -- On `Q_mid`: `X v x.1 = X (extMid (resMid v)) x.1`.
      change X v x.1 = X (extMid (resMid v)) x.1
      rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
      refine hsupp_X (v - extMid (resMid v)) x.1 fun β hβ ↦ ?_
      have hmid : lowerSuppE p q β ≠ ∅ ∧ lowerSuppE p q β ≠ Finset.univ := by
        change suppE β ≠ ∅ ∧ suppE β ≠ Finset.univ; rw [hβ]; exact x.2
      simp only [Pi.sub_apply, extMid, resMid, lowerExtMid, lowerResMid, LinearMap.coe_mk,
        AddHom.coe_mk, eq_true hmid, ↓reduceDIte, sub_self]
  have heSplit3_u' : ∀ v, eSplit3 (u' v) =
      LinearMap.prodMap
        (LinearMap.prodMap (tenOp K p (jordanBlock K (q - 1))) (cycShiftTuple K p (Fin 2)))
        u'mid (eSplit3 v) := fun v ↦ by
    refine Prod.ext (Prod.ext (funext fun γ ↦ ?_) (funext fun γ ↦ ?_)) (funext fun x ↦ ?_)
    · -- On `Q_empty`: `u'` restricts to `tenOp K p (jordanBlock K (q - 1))`.
      change u' v (toEmpty γ) = tenOp K p (jordanBlock K (q - 1)) (fun δ ↦ v (toEmpty δ)) γ
      dsimp only [u', tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun y : Fin (q + 1) ↦ 1 ≤ y.1 ∧ y.1 < q))]
      · symm
        refine Finset.sum_bij (fun t _ ↦ toT t) ?_ ?_ ?_ ?_
        · intro t _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [toT]; omega⟩
        · intro t₁ _ t₂ _ hEq
          apply Fin.ext; have := congrArg Fin.val hEq; dsimp [toT] at this; omega
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          exact ⟨⟨y.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [toT]; omega)⟩
        · intro t _
          change jordanBlock K (q - 1) (Pi.single t 1) (γ ⟨0, hp.pos⟩) * _ =
            (1 + bOp K hq_ge) (Pi.single (toT t) 1) (toT (γ ⟨0, hp.pos⟩)) * _
          rw [h1b_single_T]
          have htcond : 1 ≤ (toT t).1 ∧ (toT t).1 < q := by dsimp [toT]; omega
          simp only [eq_true htcond, ↓reduceDIte]
          have ht_eq : (⟨(toT t).1 - 1, by omega⟩ : Fin (q - 1)) = t :=
            Fin.ext (Nat.add_sub_cancel t.1 1)
          rw [ht_eq]
          congr 2; funext l
          by_cases hl : cycPerm p hp.pos l = ⟨0, hp.pos⟩
          · simp only [Function.comp_apply, hl, Function.update_self, toEmpty]
          · simp only [Function.comp_apply, Function.update_of_ne hl, toEmpty]
      · intro y _ hy
        have hnot : ¬ (1 ≤ y.1 ∧ y.1 < q) := fun h ↦
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        change (1 + bOp K hq_ge) (Pi.single y 1) (toT (γ ⟨0, hp.pos⟩)) * _ = 0
        rw [h1b_single_T]; simp only [eq_false hnot, ↓reduceDIte, zero_mul]
    · -- On `Q_univ`: `u' v (toUniv γ) = v (toUniv (γ ∘ σ))`.
      change u' v (toUniv γ) = v (toUniv (γ ∘ σ))
      dsimp only [u', tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Finset.sum_eq_single (toE (γ ⟨0, hp.pos⟩))]
      · change (1 + bOp K hq_ge) (Pi.single (toE (γ ⟨0, hp.pos⟩)) 1) (toE (γ ⟨0, hp.pos⟩)) * _ = _
        rw [h1b_single_E]
        simp only [↓reduceIte, one_mul]
        congr 1; funext l
        change Function.update (toUniv γ) ⟨0, hp.pos⟩ (toE (γ ⟨0, hp.pos⟩)) (σ l) =
          toUniv (γ ∘ σ) l
        by_cases hl : σ l = ⟨0, hp.pos⟩
        · rw [hl, Function.update_self]; change toE (γ ⟨0, hp.pos⟩) = toE (γ (σ l)); rw [hl]
        · rw [Function.update_of_ne hl]; rfl
      · intro y _ hy
        change (1 + bOp K hq_ge) (Pi.single y 1) (toE (γ ⟨0, hp.pos⟩)) * _ = 0
        rw [h1b_single_E]; simp only [hy, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · -- On `Q_mid`: `u' v x.1 = u' (extMid (resMid v)) x.1`.
      change u' v x.1 = u' (extMid (resMid v)) x.1
      rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
      refine hsupp_u' (v - extMid (resMid v)) x.1 fun β hβ ↦ ?_
      have hne1 : suppE β ≠ ∅ := by
        rw [hβ]; intro h
        exact x.2.1 (Finset.map_eq_empty.mp h)
      have hne2 : suppE β ≠ Finset.univ := by
        rw [hβ]; intro h
        apply x.2.2; ext a
        simp only [Finset.mem_univ, iff_true]
        have hm : σ.symm a ∈ (suppE x.1).map σ.symm.toEmbedding := by
          rw [h]; exact Finset.mem_univ _
        obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hm
        have : b = a := σ.symm.injective hEq
        rwa [← this]
      have hmid : lowerSuppE p q β ≠ ∅ ∧ lowerSuppE p q β ≠ Finset.univ := ⟨hne1, hne2⟩
      simp only [Pi.sub_apply, extMid, resMid, lowerExtMid, lowerResMid, LinearMap.coe_mk,
        AddHom.coe_mk, eq_true hmid, ↓reduceDIte, sub_self]
  -- Commutativity on the 3 factors, extracted via `eSplit3`.
  have hcomm0 : Commute (0 : Module.End K ((Fin p → Fin (q - 1)) → K))
      (tenOp K p (jordanBlock K (q - 1))) := Commute.zero_left _
  have hcomm2 : Commute X2 (cycShiftTuple K p (Fin 2)) := by
    rw [Commute, SemiconjBy]; refine LinearMap.ext fun w ↦ ?_
    have h1 := LinearMap.congr_fun hu'_comm_X.eq (eSplit3.symm ((0, w), 0))
    have h2 := congrArg (fun t ↦ (eSplit3 t).1.2) h1
    simp only [Module.End.mul_apply, heSplit3_X, heSplit3_u', eSplit3.apply_symm_apply,
      LinearMap.prodMap_apply] at h2
    exact h2
  have hcommMid : Commute Xmid u'mid := by
    rw [Commute, SemiconjBy]; refine LinearMap.ext fun w ↦ ?_
    have h1 := LinearMap.congr_fun hu'_comm_X.eq (eSplit3.symm ((0, 0), w))
    have h2 := congrArg (fun t ↦ (eSplit3 t).2) h1
    simp only [Module.End.mul_apply, heSplit3_X, heSplit3_u', eSplit3.apply_symm_apply,
      LinearMap.prodMap_apply] at h2
    exact h2
  rw [blockCount_bottomLayerMap_conj hu'_comm_X
      (commute_prodMap (commute_prodMap hcomm0 hcomm2) hcommMid)
      eSplit3 heSplit3_X heSplit3_u' k c,
    blockCount_bottomLayerMap_prodMap (commute_prodMap hcomm0 hcomm2) hcommMid,
    blockCount_bottomLayerMap_prodMap hcomm0 hcomm2]
  -- 4. Evaluate the 3 summands: `Q_empty`, `Q_univ`, and `Q_mid`.
  have hEmpty : blockCount (bottomLayerMap (0 : Module.End K ((Fin p → Fin (q - 1)) → K))
        (tenOp K p (jordanBlock K (q - 1))) hcomm0 k) c =
      if k = 1 then blockCount (jordanBlock K (p * q - 1)) c else 0 := by
    by_cases hk_eq : k = 1
    · subst hk_eq
      simp only [↓reduceIte]
      rw [blockCount_conj' _ _ bottomLayerZeroOneEquiv
          (bottomLayerZeroOneEquiv_map _ hcomm0) c]
      exact tenHeller_J_sub_one p hp_odd hi c hc
    · simp only [hk_eq, ↓reduceIte]
      exact blockCount_bottomLayerMap_zero_of_two_le _ hcomm0 (by omega) c
  have hUniv : blockCount (bottomLayerMap X2 (cycShiftTuple K p (Fin 2)) hcomm2 k) c =
      if k = p - 1 then blockCount (jordanBlock K (p - 2)) c else 0 :=
    theoremT_lower_Q_univ p hp_odd hk1 hkp c hc hcomm2
  -- 5. Show `Q_mid` contributes `0` mod `I_p` via `theoremT_lower_Q_mid`.
  have hMid : blockCount (bottomLayerMap Xmid u'mid hcommMid k) c = 0 :=
    theoremT_lower_Q_mid p hq_ge k c hc h₀ X u' hX_eq rfl
      htoE_fromE hfromE_toE htoE_mem htoT_not
      h1b_single_T h1b_single_E hh0_single_T hh0_single_E hcommMid
  rw [hEmpty, hUniv, hMid, add_zero]

end LowerLayers

section TheoremTMain

variable {K : Type*} [Field K]

/-- **Theorem T (Theorem 5)** (`results/half-spin-oddp-tx-proof.md` §§3.1–3.4, `2d094b2`,
independently refereed in `results/half-spin-oddp-tx-referee.md`, `87c68b4`):
for every odd prime `p`, field `K` of characteristic `p`, and integer `i ≥ 1` (with `q = p ^ i`),
`Ten(J_{q + 1}) ≡ J_{p^2 * q - p + 2} ⊕ J_{p * q - 1} (mod I_p)`. -/
theorem theoremT (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) :
    SameModIp p
      (tenOp K p (jordanBlock K (p ^ i + 1)))
      (LinearMap.prodMap
        (jordanBlock K (p ^ 2 * p ^ i - p + 2))
        (jordanBlock K (p * p ^ i - 1))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  let q := p ^ i
  have hq_ge : 3 ≤ q := le_trans hp3 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi)
  let u := tenOp K p (jordanBlock K (q + 1))
  let m₁ := p ^ 2 * q - p + 2
  let m₂ := p * q - 1
  let v := LinearMap.prodMap (jordanBlock K m₁) (jordanBlock K m₂)
  have hpi1 : p ^ (i + 1) = p * q := by dsimp [q]; rw [pow_succ']
  have hp_pi1 : p * p ^ (i + 1) = p ^ 2 * q := by rw [hpi1, sq, mul_assoc]
  have hu_nil : (u - 1) ^ (p * p ^ (i + 1)) = 0 := by
    have hsh : shift K (q + 1) ^ (p ^ (i + 1)) = 0 := by
      rw [hpi1]
      have hle : q + 1 ≤ p * q := by nlinarith
      rw [show p * q = (q + 1) + (p * q - (q + 1)) by omega, pow_add, shift_pow_self, zero_mul]
    have h1 := tenOp_inflation (K := K) p (k := i + 1) (h := jordanBlock K (q + 1)) (by
      rw [jordanBlock_sub_one]; exact hsh)
    simpa [pow_succ'] using h1
  have hv_nil : (v - 1) ^ (p * p ^ (i + 1)) = 0 := by
    have hpow : ∀ n : ℕ, (v - 1) ^ n =
        LinearMap.prodMap ((jordanBlock K m₁ - 1) ^ n) ((jordanBlock K m₂ - 1) ^ n) := by
      intro n; induction n with
      | zero => ext ⟨a, b⟩ <;> rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, pow_succ, ih]
        ext ⟨a, b⟩ <;> simp [v, LinearMap.prodMap_apply]
    rw [hpow, hp_pi1, jordanBlock_sub_one, jordanBlock_sub_one]
    have hp_le_p2q : p ≤ p ^ 2 * q := by nlinarith
    have hpq_le_p2q : p * q ≤ p ^ 2 * q := by nlinarith
    have hm1_le : m₁ ≤ p ^ 2 * q := by dsimp [m₁]; omega
    have hm2_le : m₂ ≤ p ^ 2 * q := by dsimp [m₂]; omega
    have hs1 : shift K m₁ ^ (p ^ 2 * q) = 0 := by
      rw [show p ^ 2 * q = m₁ + (p ^ 2 * q - m₁) by omega, pow_add, shift_pow_self, zero_mul]
    have hs2 : shift K m₂ ^ (p ^ 2 * q) = 0 := by
      rw [show p ^ 2 * q = m₂ + (p ^ 2 * q - m₂) by omega, pow_add, shift_pow_self, zero_mul]
    rw [hs1, hs2]; ext ⟨a, b⟩ <;> rfl
  refine sameModIp_of_bottomLayer_sameModIp p (i := i + 1) (by omega) hu_nil hv_nil ?_
  intro c hc1 hcp d hd
  -- Compute RHS layer `F_c(v) = F_c(J_{m₁}) ⊕ F_c(J_{m₂})` with `s = p ^ (i + 1) = p * q`.
  have hv_pow : v ^ (p ^ (i + 1)) - 1 =
      LinearMap.prodMap (jordanBlock K m₁ ^ (p ^ (i + 1)) - 1)
        (jordanBlock K m₂ ^ (p ^ (i + 1)) - 1) := by
    have hpow : ∀ n : ℕ,
        v ^ n = LinearMap.prodMap (jordanBlock K m₁ ^ n) (jordanBlock K m₂ ^ n) := by
      intro n; induction n with
      | zero => ext ⟨a, b⟩ <;> rfl
      | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext ⟨a, b⟩ <;> rfl
    rw [hpow]; ext ⟨a, b⟩ <;> rfl
  have hrhs : blockCount (bottomLayerMap (v ^ (p ^ (i + 1)) - 1) v
        (commute_pow_sub_one v (p ^ (i + 1))) c) d =
      blockCount (jordanBlock K (min (p * q) (m₁ - (c - 1) * (p * q)) -
          min (p * q) (m₁ - c * (p * q)))) d +
      blockCount (jordanBlock K (min (p * q) (m₂ - (c - 1) * (p * q)) -
          min (p * q) (m₂ - c * (p * q)))) d := by
    have hcongr : blockCount (bottomLayerMap (v ^ (p ^ (i + 1)) - 1) v
          (commute_pow_sub_one v (p ^ (i + 1))) c) d =
        blockCount (bottomLayerMap
          (LinearMap.prodMap (jordanBlock K m₁ ^ (p ^ (i + 1)) - 1)
            (jordanBlock K m₂ ^ (p ^ (i + 1)) - 1))
          (LinearMap.prodMap (jordanBlock K m₁) (jordanBlock K m₂))
          (commute_prodMap (commute_pow_sub_one (jordanBlock K m₁) (p ^ (i + 1)))
            (commute_pow_sub_one (jordanBlock K m₂) (p ^ (i + 1)))) c) d :=
      blockCount_bottomLayerMap_congr hv_pow _ _ c d
    rw [hcongr, blockCount_bottomLayerMap_prodMap
        (commute_pow_sub_one (jordanBlock K m₁) (p ^ (i + 1)))
        (commute_pow_sub_one (jordanBlock K m₂) (p ^ (i + 1))),
      blockCount_bottomLayerMap_jordanBlock p (i + 1),
      blockCount_bottomLayerMap_jordanBlock p (i + 1), hpi1]
  have hlhs_congr : blockCount (bottomLayerMap (u ^ (p ^ (i + 1)) - 1) u
        (commute_pow_sub_one u (p ^ (i + 1))) c) d =
      blockCount (bottomLayerMap (u ^ (p * q) - 1) u (commute_pow_sub_one u (p * q)) c) d :=
    blockCount_bottomLayerMap_congr (by rw [hpi1]) _ _ c d
  rw [hlhs_congr, hrhs]
  have hm1_split : m₁ = (p - 1) * (p * q) + (p * q - p + 2) := by
    have h1 : (p - 1) * (p * q) + p * q = p ^ 2 * q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le, sq, mul_assoc]
    have h2 : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
    dsimp [m₁]; omega
  by_cases hceq : c = p
  · rw [hceq, theoremT_top_layer_blockCount p hp_odd hi d]
    have hp_le_pq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
    have hL1 : min (p * q) (m₁ - (p - 1) * (p * q)) - min (p * q) (m₁ - p * (p * q)) =
        p * q - p + 2 := by
      have hp_le_p2q : p ≤ p ^ 2 * q := by nlinarith
      have hge : m₁ ≤ p * (p * q) := by
        rw [show p * (p * q) = p ^ 2 * q by ring]; dsimp [m₁]; omega
      rw [Nat.sub_eq_zero_of_le hge, min_eq_right (Nat.zero_le _), Nat.sub_zero,
        hm1_split, Nat.add_sub_cancel_left, min_eq_right (by omega)]
    have hL2 : min (p * q) (m₂ - (p - 1) * (p * q)) - min (p * q) (m₂ - p * (p * q)) = 0 := by
      have h1 : m₂ ≤ (p - 1) * (p * q) := by
        have : p * q ≤ (p - 1) * (p * q) := Nat.le_mul_of_pos_left (p * q) (by omega)
        dsimp [m₂]; omega
      have h2 : m₂ ≤ p * (p * q) := le_trans h1 (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
      rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2]; simp
    rw [hL1, hL2, blockCount_of_subsingleton (jordanBlock K 0), add_zero]
  · rw [theoremT_lower_layers_blockCount p hp_odd hi hc1 (by omega) d hd]
    have hL2 : blockCount (jordanBlock K (min (p * q) (m₂ - (c - 1) * (p * q)) -
          min (p * q) (m₂ - c * (p * q)))) d =
        if c = 1 then blockCount (jordanBlock K (p * q - 1)) d else 0 := by
      by_cases hc1' : c = 1
      · subst hc1'
        simp only [↓reduceIte]
        have hsub0 : (1 - 1) * (p * q) = 0 := by simp
        have h1 : min (p * q) m₂ = p * q - 1 := by dsimp [m₂]; omega
        have h2 : m₂ - p * q = 0 := by dsimp [m₂]; omega
        rw [hsub0, Nat.sub_zero, one_mul, h1, h2, min_eq_right (Nat.zero_le _), Nat.sub_zero]
      · simp only [hc1', ↓reduceIte]
        have h1 : m₂ ≤ (c - 1) * (p * q) := by
          have : p * q ≤ (c - 1) * (p * q) := Nat.le_mul_of_pos_left (p * q) (by omega)
          dsimp [m₂]; omega
        have h2 : m₂ ≤ c * (p * q) := le_trans h1 (Nat.mul_le_mul_right _ (Nat.sub_le c 1))
        rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, min_eq_right (Nat.zero_le _),
          Nat.sub_self, blockCount_of_subsingleton]
    have hL1 : blockCount (jordanBlock K (min (p * q) (m₁ - (c - 1) * (p * q)) -
          min (p * q) (m₁ - c * (p * q)))) d =
        if c = p - 1 then blockCount (jordanBlock K (p - 2)) d else 0 := by
      by_cases hcp1 : c = p - 1
      · subst hcp1
        simp only [↓reduceIte]
        have hlen : min (p * q) (m₁ - (p - 1 - 1) * (p * q)) -
            min (p * q) (m₁ - (p - 1) * (p * q)) = p - 2 := by
          rw [hm1_split, Nat.add_sub_cancel_left]
          have hsub1 : (p - 1) * (p * q) + (p * q - p + 2) - (p - 1 - 1) * (p * q) =
              p * q + (p * q - p + 2) := by
            have : (p - 1) * (p * q) = (p - 1 - 1) * (p * q) + p * q := by
              rw [← Nat.add_one_mul, show p - 1 - 1 + 1 = p - 1 by omega]
            omega
          have hp_le : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
          rw [hsub1, min_eq_left (by omega), min_eq_right (by omega)]
          omega
        rw [hlen]
      · simp only [hcp1, ↓reduceIte]
        have hlen0 : min (p * q) (m₁ - (c - 1) * (p * q)) -
            min (p * q) (m₁ - c * (p * q)) = 0 := by
          rw [hm1_split]
          have hle1 : p * q ≤ (p - 1) * (p * q) + (p * q - p + 2) - (c - 1) * (p * q) := by
            have : (c - 1 + 1) * (p * q) ≤ (p - 1) * (p * q) :=
              Nat.mul_le_mul_right (p * q) (by omega)
            rw [Nat.succ_mul] at this; omega
          have hle2 : p * q ≤ (p - 1) * (p * q) + (p * q - p + 2) - c * (p * q) := by
            have : (c + 1) * (p * q) ≤ (p - 1) * (p * q) :=
              Nat.mul_le_mul_right (p * q) (by omega)
            rw [Nat.succ_mul] at this; omega
          rw [min_eq_left hle1, min_eq_left hle2, Nat.sub_self]
        rw [hlen0, blockCount_of_subsingleton]
    rw [hL1, hL2, add_comm]

/-- **Even-parity corollary of Theorem T**: every non-`p`-divisible Jordan block of
`tenOp K p (jordanBlock K (p ^ i + 1))` has even size. -/
theorem theoremT_even_parity (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) (d : ℕ) (hd_ndvd : ¬ p ∣ d) (hd_odd : Odd d) :
    blockCount (tenOp K p (jordanBlock K (p ^ i + 1))) d = 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp.two_le; omega
  have hq_odd : Odd (p ^ i) := hp_odd.pow
  have hq_pos : 0 < p ^ i := pow_pos hp.pos i
  have hm1_even : Even (p ^ 2 * p ^ i - p + 2) := by
    have h1 : Odd (p ^ 2 * p ^ i) := hp_odd.pow.mul hq_odd
    have hge : p ≤ p ^ 2 * p ^ i := by nlinarith
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := hp_odd
    exact ⟨a - b + 1, by omega⟩
  have hm2_even : Even (p * p ^ i - 1) := by
    obtain ⟨a, ha⟩ := hp_odd.mul hq_odd
    exact ⟨a, by omega⟩
  have hne1 : d ≠ p ^ 2 * p ^ i - p + 2 := fun h ↦
    (Nat.not_even_iff_odd.mpr hd_odd) (h ▸ hm1_even)
  have hne2 : d ≠ p * p ^ i - 1 := fun h ↦
    (Nat.not_even_iff_odd.mpr hd_odd) (h ▸ hm2_even)
  have hm1_pos : 0 < p ^ 2 * p ^ i - p + 2 := by
    have : p ≤ p ^ 2 * p ^ i := by nlinarith
    omega
  have hm2_pos : 0 < p * p ^ i - 1 := by
    have : 2 ≤ p * p ^ i := by nlinarith
    omega
  rw [theoremT p hp_odd hi d hd_ndvd, blockCount_prodMap,
    blockCount_jordanBlock K hm1_pos d, blockCount_jordanBlock K hm2_pos d]
  simp [hne1, hne2]

end TheoremTMain

end OddPJordan
