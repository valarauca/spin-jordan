module

public import JordanCore.Layers
public import OddPJordan.Ten.TenHeller
import JordanCore.KrullSchmidt
import JordanCore.Orbit
import JordanCore.TensorJordan
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Theorem T (`Ten_{C_p}^{C_{p^{i+2}}}(J_{p^i + 1})`)
For every odd prime `p`, field `K` of characteristic `p`, and `i ≥ 1` (`q = p ^ i`):
`Ten(J_{q + 1}) ≡ J_{p^2 q - p + 2} ⊕ J_{p q - 1} (mod I_p)` (`theoremT`),
and in particular all non-`p`-divisible blocks have even size (`theoremT_even_parity`). -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateCore
variable {K : Type*} [Field K]

private lemma tenOp_apply (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (v : (Fin p → I) → K) (α : Fin p → I) :
    tenOp K p h v α = ∑ x : I, h (Pi.single x 1) (α ⟨0, (Fact.out : p.Prime).pos⟩) *
      v (Function.update α ⟨0, (Fact.out : p.Prime).pos⟩ x ∘ cycPerm p (Fact.out : p.Prime).pos) := by
  simp only [tenOp, Module.End.mul_apply, coordAct_apply]; rfl

private lemma tenOp_one_apply (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (v : (Fin p → I) → K) (α : Fin p → I) :
    tenOp K p (1 : Module.End K (I → K)) v α = v (α ∘ cycPerm p (Fact.out : p.Prime).pos) := by
  rw [tenOp_apply, Finset.sum_eq_single (α ⟨0, (Fact.out : p.Prime).pos⟩)
    (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma tenOp_eq_coordAct_mul_one (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) : tenOp K p h = coordAct ⟨0, (Fact.out : p.Prime).pos⟩ h * tenOp K p 1 :=
  LinearMap.ext fun v ↦ funext fun α ↦ by
    rw [tenOp_apply, Module.End.mul_apply, coordAct_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [tenOp_one_apply]

private lemma tenOp_add (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (a b : Module.End K (I → K)) : tenOp K p (a + b) = tenOp K p a + tenOp K p b := by
  rw [tenOp_eq_coordAct_mul_one, tenOp_eq_coordAct_mul_one, tenOp_eq_coordAct_mul_one, coordAct_add, add_mul]

private lemma coordAct_comp_perm {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (τ : Equiv.Perm (Fin p)) (j : Fin p) (h : Module.End K (I → K)) (v : (Fin p → I) → K) (α : Fin p → I) :
    coordAct j h v (α ∘ τ) = coordAct (τ j) h (fun β ↦ v (β ∘ τ)) α := by
  simp only [coordAct_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (congrArg v (funext fun i ↦ ?_))
  by_cases hi : i = j <;> [subst hi; skip]
  · simp
  · rw [Function.update_of_ne hi, Function.comp_apply, Function.update_of_ne fun h' ↦ hi (τ.injective h')]

private lemma tenOp_one_mul_coordAct (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (h : Module.End K (I → K)) :
    tenOp K p (1 : Module.End K (I → K)) * coordAct j h =
      coordAct (cycPerm p (Fact.out : p.Prime).pos j) h * tenOp K p 1 :=
  LinearMap.ext fun v ↦ funext fun α ↦ by
    rw [Module.End.mul_apply, Module.End.mul_apply, tenOp_one_apply, coordAct_comp_perm]
    exact congrArg (fun w ↦ coordAct _ h w α) (funext fun β ↦ (tenOp_one_apply p v β).symm)

private lemma ncProd_pow {α R : Type*} [Monoid R] (S : Finset α) (f : α → R)
    (hc : (S : Set α).Pairwise (Function.onFun Commute f)) (m : ℕ) :
    S.noncommProd f hc ^ m =
      S.noncommProd (fun a ↦ f a ^ m) (fun _ ha _ hb hne ↦ (hc ha hb hne).pow_left m |>.pow_right m) := by
  induction S using Finset.cons_induction with
  | empty => simp [Finset.noncommProd_empty]
  | cons a s ha ih =>
    have hcs : (s : Set α).Pairwise (Function.onFun Commute f) :=
      fun _ hx _ hy hne ↦ hc (Finset.mem_cons_of_mem hx) (Finset.mem_cons_of_mem hy) hne
    have hca : Commute (f a) (s.noncommProd f hcs) := Finset.noncommProd_commute _ _ _ _ fun b hb ↦
      hc (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hb) fun h ↦ ha (h ▸ hb)
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons, hca.mul_pow, ih hcs]

private lemma ncProd_eq_one {α R : Type*} [Monoid R] (S : Finset α) (f : α → R)
    (hc : (S : Set α).Pairwise (Function.onFun Commute f)) (h1 : ∀ a ∈ S, f a = 1) : S.noncommProd f hc = 1 :=
  Finset.noncommProd_induction (p := (· = 1)) _ _ _ (fun _ _ hx hy ↦ by rw [hx, hy, mul_one]) rfl h1

private lemma ncProd_one_add {α R : Type*} [Ring R] (S : Finset α) (z : α → R)
    (hc : ∀ a b : α, a ≠ b → Commute (z a) (z b)) :
    S.noncommProd (fun j ↦ 1 + z j) (fun a _ b _ hne ↦ (Commute.one_left _).add_left ((Commute.one_right _).add_right (hc a b hne))) =
      ∑ T ∈ S.powerset, T.noncommProd z (fun a _ b _ hne ↦ hc a b hne) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp [Finset.noncommProd_empty]
  | cons a S ha ih =>
    rw [Finset.noncommProd_cons, ih, add_mul, one_mul, Finset.mul_sum, Finset.cons_eq_insert,
      Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun U hU hU' ↦ by
        rcases Finset.mem_image.mp hU' with ⟨T, _, rfl⟩; exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T)))]
    congr 1
    rw [Finset.sum_image fun T₁ hT₁ T₂ hT₂ hEq ↦ by
      have := congrArg (·.erase a) hEq
      rwa [Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)),
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hT₂ h))] at this]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [← Finset.cons_eq_insert a T (fun h ↦ ha (Finset.mem_powerset.mp hT h)), Finset.noncommProd_cons]

private lemma tenOp_pow_p_mul (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (m : ℕ) :
    tenOp K p h ^ (p * m) = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (h ^ m))
      (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) := by
  rw [pow_mul, tenOp_pow_p, ncProd_pow]; exact Finset.noncommProd_congr rfl (fun j _ ↦ (coordAct_pow j h m).symm) _

private lemma blockCount_bottomLayerMap_congr {M : Type*} [AddCommGroup M] [Module K M]
    {D₁ D₂ x : Module.End K M} (hD : D₁ = D₂) (h1 : Commute D₁ x) (h2 : Commute D₂ x) (c d : ℕ) :
    blockCount (bottomLayerMap D₁ x h1 c) d = blockCount (bottomLayerMap D₂ x h2 c) d := by subst hD; rfl

private lemma bottomLayerHom_eq_bottomLayerMap {M : Type*} [AddCommGroup M] [Module K M]
    {D x : Module.End K M} (hDx : Commute D x) (k : ℕ) :
    bottomLayerHom D D x (fun v ↦ (LinearMap.congr_fun hDx.eq v).symm) k = bottomLayerMap D x hDx k :=
  LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rw [bottomLayerHom_mkQ, bottomLayerMap_mkQ]

private lemma bottomLayerHom_add {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM : Module.End K M} {DN : Module.End K N} (f₁ f₂ : M →ₗ[K] N)
    (h₁ : ∀ x, f₁ (DM x) = DN (f₁ x)) (h₂ : ∀ x, f₂ (DM x) = DN (f₂ x)) (c : ℕ) :
    bottomLayerHom DM DN (f₁ + f₂) (fun x ↦ by simp [h₁ x, h₂ x]) c =
      bottomLayerHom DM DN f₁ h₁ c + bottomLayerHom DM DN f₂ h₂ c :=
  LinearMap.ext fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩
    rw [LinearMap.add_apply, bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]; rfl

private lemma blockCount_bottomLayerMap_prodMap {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) c) d =
      blockCount (bottomLayerMap DM xM hM c) d + blockCount (bottomLayerMap DN xN hN c) d := by
  rw [blockCount_conj _ _ (bottomLayerProdEquiv DM DN c) (bottomLayerProdEquiv_map hM hN c) d, blockCount_prodMap]

private lemma blockCount_bottomLayerMap_zero_of_two_le {M : Type*} [AddCommGroup M] [Module K M]
    (x : Module.End K M) (h0 : Commute (0 : Module.End K M) x) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    blockCount (bottomLayerMap (0 : Module.End K M) x h0 k) d = 0 := by
  haveI : Subsingleton (BottomLayer (0 : Module.End K M) k) := ⟨fun a b ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨u, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨v, rfl⟩
    have hz : ∀ w : layerNum (0 : Module.End K M) k, w.1 = 0 := fun w ↦ by
      rcases w.2.2 with ⟨_, hy⟩; rw [zero_pow (by omega : k - 1 ≠ 0)] at hy; exact hy.symm
    exact congrArg _ (Subtype.ext ((hz u).trans (hz v).symm))⟩
  exact blockCount_of_subsingleton _ d

private lemma bottomLayerMap_sub_one_pow_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    {D x : Module.End K M} (hDx : Commute D x) {m : ℕ} (hm : (x - 1) ^ m = D) (k : ℕ) :
    (bottomLayerMap D x hDx k - 1) ^ m = 0 := by
  have hpow : ∀ n (v : layerNum D k), ((bottomLayerMap D x hDx k - 1) ^ n) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨((x - 1) ^ n) v.1, mapsTo_ker_inf_range_pow ((hDx.sub_right (Commute.one_right D)).pow_right n) (k - 1) ⟨v.1, v.2, rfl⟩⟩ :=
    fun n v ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih]; simp only [LinearMap.sub_apply, Module.End.one_apply, bottomLayerMap_mkQ, ← Submodule.Quotient.mk_sub]
        congr 1; apply Subtype.ext; rw [pow_succ', Module.End.mul_apply]; rfl
  refine LinearMap.ext fun z ↦ ?_; rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
  rw [hpow m v, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  change ((x - 1) ^ m) v.1 ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ k); rw [hm, LinearMap.mem_ker.mp v.2.1]; exact Submodule.zero_mem _

private lemma bottomLayerHom_tensor_j12_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] {w : Module.End K W} (hw : w ^ p = 1)
    {a b k : ℕ} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    (θ : (Fin a → K) →ₗ[K] (Fin b → K)) (hθ : ∀ v, θ (jordanBlock K a v) = jordanBlock K b (θ v))
    (hθw : ∀ x, TensorProduct.map θ (LinearMap.id : Module.End K W) ((TensorProduct.map (jordanBlock K a) w - 1) x) =
      (TensorProduct.map (jordanBlock K b) w - 1) (TensorProduct.map θ LinearMap.id x)) :
    bottomLayerHom (TensorProduct.map (jordanBlock K a) w - 1) (TensorProduct.map (jordanBlock K b) w - 1)
      (TensorProduct.map θ LinearMap.id) hθw k = 0 := by
  classical
  obtain ⟨r, d, eW, hpos, heW, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero
    (by have h := sub_one_pow_prime_pow p w 1; rwa [pow_one, hw, sub_self] at h : (w - 1) ^ p = 0)
  have h0 : ∀ j : Fin r, finrank K (BottomLayer (TensorProduct.map (jordanBlock K a) (jordanBlock K (d j)) - 1) k) = 0 ∨
      finrank K (BottomLayer (TensorProduct.map (jordanBlock K b) (jordanBlock K (d j)) - 1) k) = 0 := fun j ↦ by
    have h21 : finrank K (BottomLayer (TensorProduct.map (jordanBlock K 2) (jordanBlock K (d j)) - 1) k) = 0 ∨
        finrank K (BottomLayer (TensorProduct.map (jordanBlock K 1) (jordanBlock K (d j)) - 1) k) = 0 := by
      rw [finrank_bottomLayer_eq_blockCount _ hk1, finrank_bottomLayer_eq_blockCount _ hk1,
        blockCount_tensor_jordanBlock_two_le_prime p (hpos j).1 (hpos j).2 k, blockCount_tensor_jordanBlock_one_left,
        blockCount_jordanBlock K (hpos j).1 k]
      by_cases hkm : k = d j
      · left; subst hkm; simp [show k ≠ p by omega, show k ≠ k + 1 by omega, show ¬ (2 ≤ k ∧ k = k - 1) by omega]
      · right; simp [hkm]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h21.symm; exact h21
  let mkE (n : ℕ) := (TensorProduct.congr (LinearEquiv.refl K (Fin n → K)) eW).trans
    (TensorProduct.piRight K K (Fin n → K) fun j ↦ Fin (d j) → K)
  have hmkD : ∀ (n : ℕ) x, mkE n ((TensorProduct.map (jordanBlock K n) w - 1) x) =
      (LinearMap.piMap fun j ↦ TensorProduct.map (jordanBlock K n) (jordanBlock K (d j)) - 1) (mkE n x) := fun n x ↦ by
    have hu : ∀ z, mkE n (TensorProduct.map (jordanBlock K n) w z) =
        (LinearMap.piMap fun j ↦ TensorProduct.map (jordanBlock K n) (jordanBlock K (d j))) (mkE n z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => ext j; simp [mkE, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, heW]; rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hu x]; ext j; simp
  let Ea := (bottomLayerEquiv _ _ (mkE a) (hmkD a) k).trans (bottomLayerPiEquiv _ k)
  let Eb := (bottomLayerEquiv _ _ (mkE b) (hmkD b) k).trans (bottomLayerPiEquiv _ k)
  have hθj : ∀ j x, TensorProduct.map θ (LinearMap.id : Module.End K (Fin (d j) → K))
      ((TensorProduct.map (jordanBlock K a) (jordanBlock K (d j)) - 1) x) =
      (TensorProduct.map (jordanBlock K b) (jordanBlock K (d j)) - 1) (TensorProduct.map θ LinearMap.id x) := fun j x ↦ by
    have hc : (TensorProduct.map θ (LinearMap.id : Module.End K (Fin (d j) → K))).comp
        (TensorProduct.map (jordanBlock K a) (jordanBlock K (d j))) =
        (TensorProduct.map (jordanBlock K b) (jordanBlock K (d j))).comp (TensorProduct.map θ LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
        show θ.comp (jordanBlock K a) = (jordanBlock K b).comp θ from LinearMap.ext hθ]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply]
  refine LinearMap.ext fun z ↦ Eb.injective (by
    rw [LinearMap.zero_apply, map_zero]; ext j; rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
    have hnat : (Eb (bottomLayerHom _ _ (TensorProduct.map θ LinearMap.id) hθw k (Submodule.Quotient.mk v))) j =
        bottomLayerHom _ _ (TensorProduct.map θ (LinearMap.id : Module.End K (Fin (d j) → K))) (hθj j) k ((Ea (Submodule.Quotient.mk v)) j) := by
      simp only [Ea, Eb, LinearEquiv.trans_apply, bottomLayerHom_mkQ]
      change Submodule.Quotient.mk (⟨(mkE b (TensorProduct.map θ LinearMap.id v.1)) j, _⟩ : _) =
        Submodule.Quotient.mk (⟨TensorProduct.map θ LinearMap.id ((mkE a v.1) j), _⟩ : _)
      congr 1; apply Subtype.ext; induction v.1 using TensorProduct.inductionOn with
      | tmul _ _ => simp [mkE, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul] | add _ _ hx hy => simp [map_add, hx, hy]
    rw [hnat]; rcases h0 j with hA | hB
    · haveI : Subsingleton (BottomLayer _ k) := Module.finrank_zero_iff.mp hA; rw [Subsingleton.elim ((Ea _) j) 0, map_zero]; rfl
    · haveI : Subsingleton (BottomLayer _ k) := Module.finrank_zero_iff.mp hB; exact Subsingleton.elim _ _)

private lemma bottomLayerHom_coordAct_zero_eq_zero_of_factor (p : ℕ) [Fact p.Prime] [CharP K p]
    {n a b k : ℕ} {h₀ : Module.End K (Fin n → K)} (hh₀ : h₀ ^ p = 1)
    {ha : Module.End K (Fin a → K)} {hb : Module.End K (Fin b → K)}
    (emb : (Fin b → K) →ₗ[K] (Fin n → K)) (hemb : ∀ x, emb (hb x) = h₀ (emb x))
    (θ : (Fin a → K) →ₗ[K] (Fin b → K)) (hθ : ∀ x, θ (ha x) = hb (θ x))
    (proj : (Fin n → K) →ₗ[K] (Fin a → K)) (hproj : ∀ x, proj (h₀ x) = ha (proj x))
    (hZ : ∀ (w : Module.End K (({l : Fin p // l ≠ ⟨0, (Fact.out : p.Prime).pos⟩} → Fin n) → K)),
      w ^ p = 1 → ∀ hθw, bottomLayerHom (TensorProduct.map ha w - 1) (TensorProduct.map hb w - 1)
        (TensorProduct.map θ LinearMap.id) hθw k = 0)
    (X : Module.End K ((Fin p → Fin n) → K))
    (hX : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1)
    (hcomm : ∀ v, coordAct ⟨0, (Fact.out : p.Prime).pos⟩ (emb.comp (θ.comp proj)) (X v) =
      X (coordAct ⟨0, (Fact.out : p.Prime).pos⟩ (emb.comp (θ.comp proj)) v)) :
    bottomLayerHom X X (coordAct ⟨0, (Fact.out : p.Prime).pos⟩ (emb.comp (θ.comp proj))) hcomm k = 0 := by
  have hp : p.Prime := Fact.out; let Rest := {l : Fin p // l ≠ ⟨0, hp.pos⟩}; let φ := emb.comp (θ.comp proj)
  let eIdx : ((Fin p → Fin n) → K) ≃ₗ[K] (Fin n × (Rest → Fin n) → K) :=
    { toFun := fun v x ↦ v ((split0Idx p hp.pos (Fin n)).symm x), invFun := fun w α ↦ w (split0Idx p hp.pos (Fin n) α)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v ((split0Idx p hp.pos (Fin n)).left_inv α)
      right_inv := fun w ↦ funext fun x ↦ congrArg w ((split0Idx p hp.pos (Fin n)).right_inv x) }
  let e0 := eIdx.trans (prodFunEquivTensor K (Fin n) (Rest → Fin n))
  have hpi_exp : ∀ {B : Type*} [Fintype B] [DecidableEq B] (g : Module.End K (B → K)) (f : B → K) (r : B),
      ∑ y : B, g (Pi.single y 1) r * f y = g f r := fun g f r ↦ by
    conv_rhs => rw [show f = ∑ y, f y • Pi.single y (1 : K) from funext fun z ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hzero_map : ∀ (f : Module.End K (Fin n → K)) v, e0 (coordAct ⟨0, hp.pos⟩ f v) = TensorProduct.map f LinearMap.id (e0 v) := fun f v ↦ by
    change prodFunEquivTensor K _ _ (eIdx (coordAct ⟨0, hp.pos⟩ f v)) = _; rw [← prodFunEquivTensor_map]
    refine congrArg (prodFunEquivTensor K _ _) (funext fun ⟨a, r⟩ ↦ ?_)
    rw [prodFunOp_apply]; change coordAct ⟨0, hp.pos⟩ f v ((split0Idx p hp.pos (Fin n)).symm (a, r)) = _; rw [coordAct_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single r (fun _ _ hsr ↦ by simp [Pi.single_eq_of_ne (Ne.symm hsr)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Module.End.one_apply, Pi.single_eq_same, mul_one, split0Idx, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    exact congrArg _ (congrArg v (funext fun j ↦ by by_cases hj : j = ⟨0, hp.pos⟩ <;> [subst hj; skip] <;> simp [hj]))
  have hrest_map : ∀ (j : Rest) (f : Module.End K (Fin n → K)) v, e0 (coordAct j.1 f v) = TensorProduct.map LinearMap.id (coordAct j f) (e0 v) := fun j f v ↦ by
    change prodFunEquivTensor K _ _ (eIdx (coordAct j.1 f v)) = _; rw [← prodFunEquivTensor_map]
    refine congrArg (prodFunEquivTensor K _ _) (funext fun ⟨a, r⟩ ↦ ?_)
    rw [prodFunOp_apply, Finset.sum_eq_single a (fun _ _ hxa ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxa)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Module.End.one_apply, Pi.single_eq_same, one_mul, hpi_exp, coordAct_apply]
    change coordAct j.1 f v ((split0Idx p hp.pos (Fin n)).symm (a, r)) = _; rw [coordAct_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [split0Idx, Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte]
    exact congrArg _ (congrArg v (funext fun i ↦ by
      by_cases hi0 : i = ⟨0, hp.pos⟩
      · subst hi0; simp [Function.update_of_ne (Ne.symm j.2)]
      · by_cases hij : i = j.1
        · subst hij; simp [hi0]
        · simp [hi0, Function.update_of_ne hij, Function.update_of_ne (show (⟨i, hi0⟩ : Rest) ≠ j from fun h ↦ hij (congrArg Subtype.val h))]))
  let w : Module.End K ((Rest → Fin n) → K) := Finset.univ.noncommProd (fun j : Rest ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _)
  have hw : w ^ p = 1 := (ncProd_pow _ _ _ p).trans (ncProd_eq_one _ _ _ fun j _ ↦ by rw [← coordAct_pow, hh₀, coordAct_one])
  have heProd : ∀ v, e0 (Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) v) =
      TensorProduct.map h₀ w (e0 v) := fun v ↦ by
    let embR : Rest ↪ Fin p := ⟨Subtype.val, Subtype.val_injective⟩
    have hrest : ∀ (S : Finset Rest) u, e0 ((S.map embR).noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) u) =
        TensorProduct.map LinearMap.id (S.noncommProd (fun j : Rest ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _)) (e0 u) := fun S ↦ by
      induction S using Finset.cons_induction with
      | empty => intro _; simp [Finset.noncommProd_empty]
      | cons j S hj ih =>
        intro u; rw [Finset.map_cons, Finset.noncommProd_cons, Finset.noncommProd_cons, Module.End.mul_apply, hrest_map j, ih]
        change (TensorProduct.map (LinearMap.id : Module.End K (Fin n → K)) _).comp (TensorProduct.map LinearMap.id _) _ = _
        rw [← TensorProduct.map_comp, LinearMap.id_comp]; rfl
    have huniv : (Finset.univ : Finset (Fin p)) = Finset.cons ⟨0, hp.pos⟩ ((Finset.univ : Finset Rest).map embR) (by simp [embR]; exact fun x ↦ x.2) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, true_and, true_iff, embR, Function.Embedding.coeFn_mk]
      by_cases hj : j = ⟨0, hp.pos⟩; · exact Or.inl hj; · exact Or.inr ⟨⟨j, hj⟩, rfl⟩
    rw [Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _, Finset.noncommProd_cons, Module.End.mul_apply, hzero_map, hrest]
    change (TensorProduct.map h₀ (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp (TensorProduct.map LinearMap.id w) _ = _
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  let D := TensorProduct.map h₀ w - 1
  have mkInt : ∀ {r s : ℕ} (hr : Module.End K (Fin r → K)) (hs : Module.End K (Fin s → K))
      (g : (Fin r → K) →ₗ[K] (Fin s → K)), (∀ x, g (hr x) = hs (g x)) →
      ∀ x, TensorProduct.map g (LinearMap.id : Module.End K ((Rest → Fin n) → K)) ((TensorProduct.map hr w - 1) x) =
        (TensorProduct.map hs w - 1) (TensorProduct.map g LinearMap.id x) := fun hr hs g hg x ↦ by
    have hc : (TensorProduct.map g (LinearMap.id : Module.End K ((Rest → Fin n) → K))).comp (TensorProduct.map hr w) =
        (TensorProduct.map hs w).comp (TensorProduct.map g LinearMap.id) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, show g.comp hr = hs.comp g from LinearMap.ext hg]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply]
  have hφ_int := mkInt h₀ h₀ φ fun x ↦ by simp only [φ, LinearMap.comp_apply, hproj, hθ, hemb]
  have hD0 : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k = 0 := by
    have hfac : TensorProduct.map φ (LinearMap.id : Module.End K ((Rest → Fin n) → K)) =
        (TensorProduct.map emb LinearMap.id).comp ((TensorProduct.map θ LinearMap.id).comp (TensorProduct.map proj LinearMap.id)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp]
    have hcomp : bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k =
        (bottomLayerHom _ D (TensorProduct.map emb LinearMap.id) (mkInt hb h₀ emb hemb) k).comp
          ((bottomLayerHom _ _ (TensorProduct.map θ LinearMap.id) (mkInt ha hb θ hθ) k).comp
            (bottomLayerHom D _ (TensorProduct.map proj LinearMap.id) (mkInt h₀ ha proj hproj) k)) := by
      rw [bottomLayerHom_comp, bottomLayerHom_comp]; ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      exact congrArg _ (Subtype.ext (LinearMap.congr_fun hfac v.1))
    rw [hcomp, hZ w hw (mkInt ha hb θ hθ), LinearMap.zero_comp, LinearMap.comp_zero]
  have heD : ∀ v, e0 (X v) = D (e0 v) := fun v ↦ by rw [hX, LinearMap.sub_apply, Module.End.one_apply, map_sub, heProd]; rfl
  have heD' : ∀ y, e0.symm (D y) = X (e0.symm y) := fun y ↦ e0.injective (by rw [e0.apply_symm_apply, heD, e0.apply_symm_apply])
  have hconj : bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ φ) hcomm k =
      (bottomLayerHom D X e0.symm.toLinearMap heD' k).comp
        ((bottomLayerHom D D (TensorProduct.map φ LinearMap.id) hφ_int k).comp (bottomLayerHom X D e0.toLinearMap heD k)) := by
    rw [bottomLayerHom_comp, bottomLayerHom_comp]; ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ, LinearEquiv.coe_coe]
    exact congrArg _ (Subtype.ext (by change coordAct ⟨0, hp.pos⟩ φ v.1 = e0.symm _; rw [← hzero_map, e0.symm_apply_apply]))
  rw [hconj, hD0, LinearMap.zero_comp, LinearMap.comp_zero]

end PrivateCore

section PrivateTopLayer
variable {K : Type*} [Field K]

private lemma alternating_choose_pow_sum {R : Type*} [CommRing R] :
    ∀ (n k : ℕ) (a : R), k ≤ n →
      ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (m + a) ^ k =
        if k < n then 0 else (Nat.factorial n : R) := by
  intro n; induction n with
  | zero => intro k a hk; obtain rfl : k = 0 := by omega; simp
  | succ n ih =>
    intro k a hk
    have hdelta : ∀ f : ℕ → R,
        ∑ m ∈ Finset.range (n + 2), (-1 : R) ^ (n + 1 - m) * (Nat.choose (n + 1) m : R) * f m =
        ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * (f (m + 1) - f m) := fun f ↦ by
      rw [Finset.sum_range_succ']
      have hsp : ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n + 1 - (m + 1)) * (Nat.choose (n + 1) (m + 1) : R) * f (m + 1) =
          (∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f (m + 1)) +
          ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n (m + 1) : R) * f (m + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
      have hsh : (∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n (m + 1) : R) * f (m + 1)) +
          (-1 : R) ^ (n + 1 - 0) * (Nat.choose (n + 1) 0 : R) * f 0 =
          -(∑ m ∈ Finset.range (n + 1), (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f m) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
        rw [Finset.sum_range_succ' (fun m ↦ (-1 : R) ^ (n - m) * (Nat.choose n m : R) * f m)]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, neg_add, pow_succ]
        rw [show (-1 : R) ^ n * (-1) * 1 * f 0 = -((-1 : R) ^ n * 1 * f 0) by ring, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [show n - m = (n - (m + 1)) + 1 by have := Finset.mem_range.mp hm; omega, pow_succ]; ring
      rw [hsp, add_assoc, hsh, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdelta (fun m ↦ ((m : R) + a) ^ k)]
    cases k with
    | zero => simp
    | succ k =>
      have hdiff : ∀ m : ℕ, (((m + 1 : ℕ) : R) + a) ^ (k + 1) - ((m : R) + a) ^ (k + 1) =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : R) * ((m : R) + a) ^ j := fun m ↦ by
        rw [show (((m + 1 : ℕ) : R) + a) = ((m : R) + a) + 1 by push_cast; ring, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [← ih j a (by have := Finset.mem_range.mp hj; omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      by_cases hlt : k + 1 < n + 1
      · simp only [hlt, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by simp [show j < n by have := Finset.mem_range.mp hj; omega]
      · obtain rfl : k = n := by omega
        simp only [lt_self_iff_false, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.mp hj], zero_add]
        simp [Nat.choose_succ_self_right, Nat.factorial_succ]

private lemma alternating_choose_pow_sum_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∑ m ∈ Finset.range p, (-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ p = 0 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hfermat : ∀ m : ℕ, (m : K) ^ p = (m : K) := fun m ↦ by
    induction m with | zero => rw [Nat.cast_zero, zero_pow hp.ne_zero] | succ m ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  rw [show p = (p - 1) + 1 by omega]
  have h1 := alternating_choose_pow_sum (R := K) (p - 1) 1 0 (by omega)
  simp only [add_zero, pow_one, show 1 < p - 1 by omega, ↓reduceIte] at h1; simpa only [hfermat] using h1

private def topRsub (K : Type*) [Field K] (p q : ℕ) (hp : 0 < p) : Submodule K ((Fin p → Fin (q + 1)) → K) where
  carrier := {v | (∀ β j₁ j₂, j₁ ≠ j₂ → (β j₁).1 ≠ 0 → (β j₂).1 ≠ 0 → v β = 0) ∧
    ∀ j : Fin p, v (Function.update (fun _ ↦ ⟨0, Nat.succ_pos q⟩) j ⟨q, by omega⟩) =
      v (Function.update (fun _ ↦ ⟨0, Nat.succ_pos q⟩) ⟨0, hp⟩ ⟨q, by omega⟩)}
  add_mem' hv hw := ⟨fun β j₁ j₂ hne h1 h2 ↦ by simp [hv.1 β j₁ j₂ hne h1 h2, hw.1 β j₁ j₂ hne h1 h2], fun j ↦ by simp [hv.2 j, hw.2 j]⟩
  zero_mem' := ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' _ _ hv := ⟨fun β j₁ j₂ hne h1 h2 ↦ by simp [hv.1 β j₁ j₂ hne h1 h2], fun j ↦ by simp [hv.2 j]⟩

private lemma topRsub_cases {p q : ℕ} (hq : 3 ≤ q) (β : Fin p → Fin (q + 1)) :
    β = (fun _ ↦ ⟨0, Nat.succ_pos q⟩) ∨
    (∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ (β j₁).1 ≠ 0 ∧ (β j₂).1 ≠ 0) ∨
    (∃ j : Fin p, β = Function.update (fun _ ↦ ⟨0, Nat.succ_pos q⟩) j ⟨q, by omega⟩) ∨
    (∃ (j : Fin p) (r : Fin (q - 1)), β = Function.update (fun _ ↦ ⟨0, Nat.succ_pos q⟩) j ⟨r.1 + 1, by omega⟩) := by
  by_cases h0 : β = fun _ ↦ ⟨0, Nat.succ_pos q⟩
  · exact Or.inl h0
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin p, (β j).1 ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext fun j ↦ Fin.ext (hall j))
    by_cases h2 : ∃ j₁ : Fin p, j₁ ≠ j₀ ∧ (β j₁).1 ≠ 0
    · obtain ⟨j₁, hne, hj₁⟩ := h2; exact Or.inr (Or.inl ⟨j₁, j₀, hne, hj₁, hj₀⟩)
    · push Not at h2
      have hβ : β = Function.update (fun _ ↦ ⟨0, Nat.succ_pos q⟩) j₀ (β j₀) := funext fun l ↦ by
        by_cases h : l = j₀; · subst h; simp; · rw [Function.update_of_ne h]; exact Fin.ext (h2 l h)
      by_cases hqeq : (β j₀).1 = q
      · exact Or.inr (Or.inr (Or.inl ⟨j₀, by rw [hβ, show β j₀ = ⟨q, by omega⟩ from Fin.ext hqeq]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j₀, ⟨(β j₀).1 - 1, by have := (β j₀).2; omega⟩,
          by rw [hβ]; congr 1; exact Fin.ext (by dsimp; omega)⟩))

private lemma topRsub_reconstruct {p q : ℕ} (hp : 0 < p) (hq : 3 ≤ q)
    (v : (Fin p → Fin (q + 1)) → K) (hv : v ∈ topRsub K p q hp) :
    let z0 : Fin (q + 1) := ⟨0, Nat.succ_pos q⟩
    let zq : Fin (q + 1) := ⟨q, by omega⟩
    v = v (fun _ ↦ z0) • Pi.single (fun _ ↦ z0) 1 +
      v (Function.update (fun _ ↦ z0) ⟨0, hp⟩ zq) • ∑ k : Fin p, Pi.single (Function.update (fun _ ↦ z0) k zq) 1 +
      ∑ j : Fin p, ∑ r : Fin (q - 1),
        v (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩) •
          Pi.single (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩) 1 := by
  intro z0 zq; funext β
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
  have h0ne : ∀ (k : Fin p) (y : Fin (q + 1)), y.1 ≠ 0 → (fun _ : Fin p ↦ z0) ≠ Function.update (fun _ ↦ z0) k y :=
    fun k y hy h ↦ hy (by simpa [z0] using (congrArg Fin.val (congrFun h k)).symm)
  have hqr : ∀ (k j : Fin p) (r : Fin (q - 1)), Function.update (fun _ ↦ z0) k zq ≠
      Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩ := fun k j r h ↦ by
    have := congrArg Fin.val (congrFun h k)
    by_cases hkj : k = j <;> [subst hkj; skip] <;> [simp [zq] at this; simp [zq, Function.update_of_ne hkj] at this] <;> have := r.2 <;> omega
  rcases topRsub_cases hq β with rfl | ⟨j₁, j₂, hne, h1, h2⟩ | ⟨j₀, rfl⟩ | ⟨j₀, r₀, rfl⟩
  · simp [h0ne _ zq (by omega), h0ne _ _ (Nat.succ_ne_zero _)]
  · have hnu : ∀ (k : Fin p) (y : Fin (q + 1)), β ≠ Function.update (fun _ ↦ z0) k y := fun k y h ↦ by
      by_cases hk : j₁ = k
      · subst hk; exact h2 (by simpa [z0, Function.update_of_ne hne.symm] using congrArg Fin.val (congrFun h j₂))
      · exact h1 (by simpa [z0, Function.update_of_ne hk] using congrArg Fin.val (congrFun h j₁))
    rw [hv.1 β j₁ j₂ hne h1 h2]; simp [show β ≠ fun _ ↦ z0 from fun h ↦ h1 (by simp [h, z0]), hnu]
  · rw [hv.2 j₀]
    simp only [(h0ne j₀ zq (by omega)).symm, hqr j₀, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j₀ (fun k _ hkj ↦ if_neg fun h ↦ by
        have := congrArg Fin.val (congrFun h j₀); simp [z0, zq, Function.update_of_ne hkj.symm] at this; omega)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [(h0ne j₀ _ (Nat.succ_ne_zero _)).symm, (hqr · j₀ r₀).symm, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [if_neg fun h ↦ by simpa [z0, Function.update_of_ne (Ne.symm hj)] using congrArg Fin.val (congrFun h j₀), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by
        rw [if_neg fun h ↦ hr (Fin.ext (by have := congrArg Fin.val (congrFun h j₀); simp at this; omega)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma topLayer_X_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) :
    let q := p ^ i; let u := tenOp K p (jordanBlock K (q + 1))
    let z : Fin p → Module.End K ((Fin p → Fin (q + 1)) → K) := fun j ↦ coordAct j (shift K (q + 1) ^ q)
    (u ^ (p * q) - 1) ^ (p - 1) = ((p - 1).factorial : K) •
      ∑ j : Fin p, (Finset.univ.erase j).noncommProd z (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) := by
  intro q u z; have hp : p.Prime := Fact.out; have hq_pos : 0 < q := pow_pos hp.pos i
  have hz_sq : ∀ j, z j ^ 2 = 0 := fun j ↦ by
    change coordAct j _ ^ 2 = 0; rw [← coordAct_pow, ← pow_mul, shift_pow_eq_zero_of_le K (by omega), coordAct_zero]
  have hz_c : ∀ a b : Fin p, a ≠ b → Commute (z a) (z b) := fun _ _ hne ↦ coordAct_comm hne _ _
  have hpw (S : Finset (Fin p)) : (S : Set (Fin p)).Pairwise (Function.onFun Commute z) := fun a _ b _ ↦ hz_c a b
  have hJq : jordanBlock K (q + 1) ^ q = 1 + shift K (q + 1) ^ q := by
    have h := sub_one_pow_prime_pow (K := K) p (jordanBlock K (q + 1)) i; rw [jordanBlock_sub_one] at h; exact eq_add_of_sub_eq' h.symm
  have hupq : u ^ (p * q) = Finset.univ.noncommProd (fun j ↦ 1 + z j)
      (fun a _ b _ hne ↦ (Commute.one_left _).add_left ((Commute.one_right _).add_right (hz_c a b hne))) := by
    rw [tenOp_pow_p_mul]; exact Finset.noncommProd_congr rfl (fun _ _ ↦ by rw [hJq, coordAct_add, coordAct_one]) _
  have hupq_pow : ∀ m : ℕ, (u ^ (p * q)) ^ m =
      ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset, ((m : K) ^ S.card) • S.noncommProd z (hpw S) := fun m ↦ by
    have h1zm : ∀ j : Fin p, (1 + z j) ^ m = 1 + (m : K) • z j := fun j ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, show z j * z j = z j ^ 2 from (sq _).symm,
          hz_sq j, smul_zero, add_zero, add_assoc, Nat.cast_succ, add_smul, one_smul]
    have hcm : ∀ a b : Fin p, a ≠ b → Commute ((m : K) • z a) ((m : K) • z b) := fun a b hne ↦ ((hz_c a b hne).smul_left _).smul_right _
    rw [hupq, ncProd_pow, Finset.noncommProd_congr rfl (fun j _ ↦ h1zm j) _, ncProd_one_add _ _ hcm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    induction S using Finset.cons_induction with
    | empty => simp [Finset.noncommProd_empty]
    | cons a T ha ih => rw [Finset.noncommProd_cons, Finset.noncommProd_cons, ih, Finset.card_cons, pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul]
  have hbin : (u ^ (p * q) - 1) ^ (p - 1) = ∑ m ∈ Finset.range p,
      ((-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K)) • (u ^ (p * q)) ^ m := by
    rw [sub_eq_add_neg, ((Commute.one_right _).neg_right).add_pow (p - 1), Nat.sub_add_cancel hp.one_le]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (-1 : Module.End K _) ^ (p - 1 - m) = ((-1 : K) ^ (p - 1 - m)) • (1 : Module.End K _) by rw [show (-1 : Module.End K _) = (-1 : K) • 1 by simp, smul_pow, one_pow],
      show ((Nat.choose (p - 1) m : ℕ) : Module.End K _) = (Nat.choose (p - 1) m : K) • (1 : Module.End K _) by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one],
      mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_smul]; congr 1; ring
  rw [hbin]; simp_rw [hupq_pow, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hcol : ∀ S ∈ (Finset.univ : Finset (Fin p)).powerset,
      ∑ m ∈ Finset.range p, ((-1 : K) ^ (p - 1 - m) * (Nat.choose (p - 1) m : K) * (m : K) ^ S.card) • S.noncommProd z (hpw S) =
      (if S.card = p - 1 then ((p - 1).factorial : K) else 0) • S.noncommProd z (hpw S) := fun S _ ↦ by
    rw [← Finset.sum_smul]; congr 1; have hle : S.card ≤ p := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    by_cases hcp : S.card = p
    · rw [hcp, if_neg (by omega)]; exact alternating_choose_pow_sum_prime p hp_odd
    · have h1 := alternating_choose_pow_sum (R := K) (p - 1) S.card 0 (by omega)
      rw [Nat.sub_add_cancel hp.one_le] at h1; simp only [add_zero] at h1; rw [h1]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hcol, ← Finset.sum_subset (fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S) :
    Finset.univ.image (fun j : Fin p ↦ Finset.univ.erase j) ⊆ Finset.univ.powerset)]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ hEq ↦ by
      by_contra hne; have : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [hEq] at this; exact (Finset.mem_erase.mp this).1 rfl), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, if_pos rfl]
  · intro S _ hnot; rw [if_neg fun hc ↦ by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (Finset.univ \ S).card = 1 by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc]; omega)
      refine hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ha hEq ↦ by subst hEq; exact (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self a)).2 ha,
        fun hne' ↦ by by_contra ha; exact hne' (Finset.mem_singleton.mp (hj ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩))⟩, zero_smul]

private lemma topLayer_range_and_dim (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) :
    let q := p ^ i
    LinearMap.range ((tenOp K p (jordanBlock K (q + 1)) ^ (p * q) - 1) ^ (p - 1)) = topRsub K p q (Fact.out : p.Prime).pos ∧
    finrank K (topRsub K p q (Fact.out : p.Prime).pos) = p * q - p + 2 := by
  intro q; have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq : 3 ≤ q := le_trans hp3 (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos hi)
  let z0 : Fin (q + 1) := ⟨0, Nat.succ_pos q⟩; let zq : Fin (q + 1) := ⟨q, by omega⟩
  let Nq : Module.End K (Fin (q + 1) → K) := shift K (q + 1) ^ q
  let z (j : Fin p) : Module.End K ((Fin p → Fin (q + 1)) → K) := coordAct j Nq
  have hpw (S : Finset (Fin p)) : (S : Set (Fin p)).Pairwise (Function.onFun Commute z) := fun _ _ _ _ hne ↦ coordAct_comm hne _ _
  have hNq : ∀ y x : Fin (q + 1), Nq (Pi.single y (1 : K)) x = if x.1 = 0 ∧ y.1 = q then 1 else 0 := fun y x ↦ by
    dsimp [Nq]; rw [shift_pow_apply]; by_cases hlt : x.1 + q < q + 1
    · simp only [hlt, ↓reduceDIte, show x.1 = 0 by omega, true_and, Pi.single_apply,
        show (⟨0 + q, hlt⟩ : Fin (q + 1)) = y ↔ y.1 = q by rw [Fin.ext_iff]; dsimp; omega]
    · simp only [hlt, ↓reduceDIte, show x.1 ≠ 0 by omega, false_and, ↓reduceIte]
  have hprod : ∀ (S : Finset (Fin p)) (w : (Fin p → Fin (q + 1)) → K) β,
      S.noncommProd z (hpw S) w β = if ∀ l ∈ S, (β l).1 = 0 then w (fun l ↦ if l ∈ S then zq else β l) else 0 := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _ _; simp [Finset.noncommProd_empty]
    | cons a S ha ih =>
      intro w β; rw [Finset.noncommProd_cons, Module.End.mul_apply, coordAct_apply]; simp_rw [hNq, ite_mul, one_mul, zero_mul]
      by_cases hβa : (β a).1 = 0
      · rw [Finset.sum_eq_single zq (fun _ _ hy ↦ by simp [show _ ≠ q from fun h ↦ hy (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [hβa, true_and, ↓reduceIte, ih]
        have hiff : (∀ l ∈ S, (Function.update β a zq l).1 = 0) ↔ ∀ l ∈ Finset.cons a S ha, (β l).1 = 0 :=
          ⟨fun h l hl ↦ (Finset.mem_cons.mp hl).elim (· ▸ hβa) fun hlS ↦ by simpa [Function.update_of_ne (show l ≠ a from fun e ↦ ha (e ▸ hlS))] using h l hlS,
           fun h l hlS ↦ by rw [Function.update_of_ne (show l ≠ a from fun e ↦ ha (e ▸ hlS))]; exact h l (Finset.mem_cons_of_mem hlS)⟩
        by_cases hc : ∀ l ∈ S, (Function.update β a zq l).1 = 0
        · simp only [eq_true hc, eq_true (hiff.mp hc), ↓reduceIte]
          exact congrArg w (funext fun l ↦ by by_cases hla : l = a <;> [subst hla; by_cases hlS : l ∈ S] <;> simp [ha, hlS, hla])
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ↓reduceIte]
      · simp only [show ¬ ∀ l ∈ Finset.cons a S ha, (β l).1 = 0 from fun h ↦ hβa (h a (Finset.mem_cons_self a S)), ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [hβa]
  let Ep1 : Module.End K ((Fin p → Fin (q + 1)) → K) := ∑ j : Fin p, (Finset.univ.erase j).noncommProd z (hpw _)
  have hEp1_s : ∀ (j : Fin p) (y : Fin (q + 1)), Ep1 (Pi.single (Function.update (fun _ ↦ zq) j y) 1) =
      if y = zq then ∑ k : Fin p, Pi.single (Function.update (fun _ ↦ z0) k zq) (1 : K) else Pi.single (Function.update (fun _ ↦ z0) j y) 1 :=
    fun j y ↦ funext fun β ↦ by
      simp only [Ep1, LinearMap.coe_sum, Finset.sum_apply, hprod]
      have ht : ∀ k : Fin p, (if ∀ l ∈ Finset.univ.erase k, (β l).1 = 0 then
          (Pi.single (Function.update (fun _ ↦ zq) j y) (1 : K)) (fun l ↦ if l ∈ Finset.univ.erase k then zq else β l) else 0) =
          if β = Function.update (fun _ ↦ z0) k y ∧ (y = zq ∨ k = j) then 1 else 0 := fun k ↦ by
        by_cases h1 : ∀ l ∈ Finset.univ.erase k, (β l).1 = 0
        · simp only [h1, ↓reduceIte, Pi.single_apply]
          have hiff : (fun l ↦ if l ∈ Finset.univ.erase k then zq else β l) = Function.update (fun _ ↦ zq) j y ↔
              β = Function.update (fun _ ↦ z0) k y ∧ (y = zq ∨ k = j) := by
            constructor
            · intro hEq
              have hk : β k = if k = j then y else zq := by
                have := congrFun hEq k; by_cases hkj : k = j <;> [subst hkj; skip] <;> simpa [hkj] using this
              have hdisj : y = zq ∨ k = j := by by_cases hkj : k = j; · exact Or.inr hkj; · left; have := congrFun hEq j; simp [hkj] at this; exact this.symm
              refine ⟨funext fun l ↦ ?_, hdisj⟩
              by_cases hlk : l = k
              · subst hlk; rcases hdisj with rfl | rfl <;> simp [hk]
              · rw [Function.update_of_ne hlk]; exact Fin.ext (h1 l (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ _⟩))
            · rintro ⟨rfl, rfl | rfl⟩ <;> funext l <;> by_cases hlk : l = k <;> [subst hlk; skip] <;> simp [hlk]
              · by_cases hkj : l = j <;> [subst hkj; skip] <;> simp [hkj]
              · by_cases hlj : l = j <;> [subst hlj; skip] <;> simp [hlj]
          simp only [hiff]
        · simp only [h1, ↓reduceIte]
          rw [if_neg fun ⟨hβ, _⟩ ↦ h1 fun l hl ↦ by rw [hβ, Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
      simp_rw [ht]; by_cases hy : y = zq
      · subst hy; simp [Finset.sum_apply, Pi.single_apply]
      · simp only [hy, false_or, ↓reduceIte, Pi.single_apply]
        rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hXp := topLayer_X_pow_pred (K := K) p hp_odd hi
  have hfact_ne : ((p - 1).factorial : K) ≠ 0 := natCast_factorial_ne_zero p (Nat.sub_lt hp.pos one_pos)
  have hrg : LinearMap.range ((tenOp K p (jordanBlock K (q + 1)) ^ (p * q) - 1) ^ (p - 1)) = topRsub K p q hp.pos := by
    ext v; constructor
    · rintro ⟨w, rfl⟩; rw [hXp, LinearMap.smul_apply]
      refine (topRsub K p q hp.pos).smul_mem _ ⟨fun β j₁ j₂ hne h1 h2 ↦ ?_, fun j ↦ ?_⟩
      · simp only [LinearMap.coe_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hprod, if_neg fun hall ↦ by
          by_cases hj1 : j₁ = j
          · exact h2 (hall j₂ (Finset.mem_erase.mpr ⟨hj1 ▸ hne.symm, Finset.mem_univ _⟩))
          · exact h1 (hall j₁ (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩))]
      · have hev : ∀ k : Fin p, Ep1 w (Function.update (fun _ ↦ z0) k zq) = w (fun _ ↦ zq) := fun k ↦ by
          simp only [Ep1, LinearMap.coe_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single k]
          · rw [hprod, if_pos fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
            exact congrArg w (funext fun l ↦ by by_cases hlk : l = k <;> [subst hlk; skip] <;> simp [hlk])
          · intro l _ hlk; rw [hprod, if_neg fun hall ↦ by have := hall k (Finset.mem_erase.mpr ⟨Ne.symm hlk, Finset.mem_univ _⟩); simp [zq] at this; omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (hev j).trans (hev ⟨0, hp.pos⟩).symm
    · intro hv
      let w : (Fin p → Fin (q + 1)) → K :=
        v (fun _ ↦ z0) • Pi.single (Function.update (fun _ ↦ zq) ⟨0, hp.pos⟩ z0) 1 +
        v (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq) • Pi.single (fun _ ↦ zq) 1 +
        ∑ j : Fin p, ∑ r : Fin (q - 1), v (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩) •
          Pi.single (Function.update (fun _ ↦ zq) j ⟨r.1 + 1, by omega⟩) 1
      refine ⟨((p - 1).factorial : K)⁻¹ • w, ?_⟩
      rw [hXp, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hfact_ne, one_smul]
      conv_rhs => rw [topRsub_reconstruct hp.pos hq v hv]
      simp only [w, map_add, map_smul, map_sum, hEp1_s ⟨0, hp.pos⟩ z0,
        if_neg (show z0 ≠ zq from fun h ↦ by have := congrArg Fin.val h; dsimp [z0, zq] at this; omega),
        show Function.update (fun _ : Fin p ↦ z0) ⟨0, hp.pos⟩ z0 = fun _ ↦ z0 from Function.update_eq_self _ _,
        show (fun _ : Fin p ↦ zq) = Function.update (fun _ ↦ zq) ⟨0, hp.pos⟩ zq from (Function.update_eq_self _ _).symm,
        hEp1_s ⟨0, hp.pos⟩ zq, if_pos rfl]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [hEp1_s j ⟨r.1 + 1, by omega⟩, if_neg fun h ↦ by have := congrArg Fin.val h; dsimp [zq] at this; omega]
  refine ⟨hrg, ?_⟩
  let eR_to : topRsub K p q hp.pos →ₗ[K] (Unit ⊕ (Fin p × Fin (q - 1)) ⊕ Unit → K) :=
    { toFun := fun v x ↦ match x with
        | Sum.inl () => v.1 (fun _ ↦ z0)
        | Sum.inr (Sum.inl (j, r)) => v.1 (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩)
        | Sum.inr (Sum.inr ()) => v.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq)
      map_add' := fun _ _ ↦ funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟨_, _⟩ | ⟨⟩⟩ <;> rfl
      map_smul' := fun _ _ ↦ funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟨_, _⟩ | ⟨⟩⟩ <;> rfl }
  have hinj : Function.Injective eR_to := (injective_iff_map_eq_zero eR_to).mpr fun v hv ↦ Subtype.ext <| by
    rw [topRsub_reconstruct hp.pos hq v.1 v.2, show v.1 (fun _ ↦ z0) = 0 from congrFun hv (Sum.inl ()),
      show v.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq) = 0 from congrFun hv (Sum.inr (Sum.inr ())),
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by rw [show v.1 _ = 0 from congrFun hv (Sum.inr (Sum.inl (j, r))), zero_smul]]
    simp
  have hsurj : Function.Surjective eR_to := fun f ↦ by
    let w : (Fin p → Fin (q + 1)) → K :=
      f (Sum.inl ()) • Pi.single (Function.update (fun _ ↦ zq) ⟨0, hp.pos⟩ z0) 1 +
      f (Sum.inr (Sum.inr ())) • Pi.single (fun _ ↦ zq) 1 +
      ∑ j : Fin p, ∑ r : Fin (q - 1), f (Sum.inr (Sum.inl (j, r))) •
        Pi.single (Function.update (fun _ ↦ zq) j ⟨r.1 + 1, by omega⟩) 1
    have hmem : Ep1 w ∈ topRsub K p q hp.pos := by
      rw [← hrg]; refine ⟨((p - 1).factorial : K)⁻¹ • w, ?_⟩
      rw [hXp, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hfact_ne, one_smul]
    refine ⟨⟨Ep1 w, hmem⟩, funext fun x ↦ ?_⟩
    have hEw : Ep1 w = f (Sum.inl ()) • Pi.single (fun _ ↦ z0) 1 +
        f (Sum.inr (Sum.inr ())) • ∑ k : Fin p, Pi.single (Function.update (fun _ ↦ z0) k zq) 1 +
        ∑ j : Fin p, ∑ r : Fin (q - 1), f (Sum.inr (Sum.inl (j, r))) •
          Pi.single (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩) 1 := by
      simp only [w, map_add, map_smul, map_sum, hEp1_s ⟨0, hp.pos⟩ z0,
        if_neg (show z0 ≠ zq from fun h ↦ by have := congrArg Fin.val h; dsimp [z0, zq] at this; omega),
        show Function.update (fun _ : Fin p ↦ z0) ⟨0, hp.pos⟩ z0 = fun _ ↦ z0 from Function.update_eq_self _ _,
        show (fun _ : Fin p ↦ zq) = Function.update (fun _ ↦ zq) ⟨0, hp.pos⟩ zq from (Function.update_eq_self _ _).symm,
        hEp1_s ⟨0, hp.pos⟩ zq, if_pos rfl]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [hEp1_s j ⟨r.1 + 1, by omega⟩, if_neg fun h ↦ by have := congrArg Fin.val h; dsimp [zq] at this; omega]
    have h0ne : ∀ (k : Fin p) (y : Fin (q + 1)), y.1 ≠ 0 → (fun _ : Fin p ↦ z0) ≠ Function.update (fun _ ↦ z0) k y :=
      fun k y hy h ↦ hy (by simpa [z0] using (congrArg Fin.val (congrFun h k)).symm)
    have hqr : ∀ (k j : Fin p) (r : Fin (q - 1)), Function.update (fun _ ↦ z0) k zq ≠
        Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩ := fun k j r h ↦ by
      have := congrArg Fin.val (congrFun h k)
      by_cases hkj : k = j <;> [subst hkj; skip] <;> [simp [zq] at this; simp [zq, Function.update_of_ne hkj] at this] <;> have := r.2 <;> omega
    rcases x with ⟨⟩ | ⟨⟨j, r⟩ | ⟨⟩⟩
    · change Ep1 w (fun _ ↦ z0) = _; rw [hEw]; simp [h0ne _ zq (by omega), h0ne _ _ (Nat.succ_ne_zero _)]
    · change Ep1 w (Function.update (fun _ ↦ z0) j ⟨r.1 + 1, by omega⟩) = _; rw [hEw]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply,
        (h0ne j _ (Nat.succ_ne_zero _)).symm, (hqr · j r).symm, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ Finset.sum_eq_zero fun s _ ↦ by
          rw [if_neg fun h ↦ by simpa [z0, Function.update_of_ne (Ne.symm hkj)] using congrArg Fin.val (congrFun h j), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single r (fun s _ hsr ↦ by
          rw [if_neg fun h ↦ hsr (Fin.ext (by have := congrArg Fin.val (congrFun h j); simp at this; omega)), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · change Ep1 w (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ zq) = _; rw [hEw]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply,
        (h0ne ⟨0, hp.pos⟩ zq (by omega)).symm, hqr ⟨0, hp.pos⟩, ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ⟨0, hp.pos⟩ (fun k _ hk0 ↦ if_neg fun h ↦ by
          have := congrArg Fin.val (congrFun h ⟨0, hp.pos⟩); simp [z0, zq, Function.update_of_ne hk0.symm] at this; omega)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [(LinearEquiv.ofBijective eR_to ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  have hmul : p * (q - 1) = p * q - p := Nat.mul_sub_one p q; have hle : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega); omega

private lemma topLayer_finrank_ker_eq_one (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : 3 ≤ q)
    (hR_inv : ∀ v ∈ topRsub K p q (Fact.out : p.Prime).pos,
      tenOp K p (jordanBlock K (q + 1)) v ∈ topRsub K p q (Fact.out : p.Prime).pos) :
    finrank K (LinearMap.ker (LinearMap.restrict (tenOp K p (jordanBlock K (q + 1))) hR_inv - 1)) = 1 := by
  have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos
  let z0 : Fin (q + 1) := ⟨0, Nat.succ_pos q⟩; let zq : Fin (q + 1) := ⟨q, by omega⟩
  let u := tenOp K p (jordanBlock K (q + 1))
  have hu_apply : ∀ (v : (Fin p → Fin (q + 1)) → K) β, u v β = v (β ∘ σ) +
      if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then v (Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ ∘ σ) else 0 := fun v β ↦ by
    rw [tenOp_apply]
    have hjb : ∀ y : Fin (q + 1), jordanBlock K (q + 1) (Pi.single y (1 : K)) (β ⟨0, hp.pos⟩) =
        (if β ⟨0, hp.pos⟩ = y then 1 else 0) +
        (if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then if (⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ : Fin (q + 1)) = y then 1 else 0 else 0) := fun y ↦ by
      simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val, Pi.single_apply]; congr 1; split_ifs <;> rfl
    simp_rw [hjb, add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single (β ⟨0, hp.pos⟩) (fun _ _ hy ↦ by simp [Ne.symm hy]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [σ]
    · split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨(β ⟨0, hp.pos⟩).1 + 1, hlt⟩ (fun _ _ hy ↦ by simp [Ne.symm hy]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [σ]
      · exact Finset.sum_eq_zero fun _ _ ↦ by simp
  let e0v : (Fin p → Fin (q + 1)) → K := Pi.single (fun _ ↦ z0) (1 : K)
  have he0_mem : e0v ∈ topRsub K p q hp.pos := ⟨fun β j₁ _ _ h1 _ ↦ Pi.single_eq_of_ne (fun h ↦ h1 (by simp [h, z0])) _,
    fun j ↦ by simp [e0v, show ∀ k : Fin p, Function.update (fun _ ↦ z0) k zq ≠ fun _ ↦ z0 from
      fun k h ↦ by have := congrArg Fin.val (congrFun h k); simp [z0, zq] at this; omega]⟩
  have he0_ker : (⟨e0v, he0_mem⟩ : topRsub K p q hp.pos) ∈ LinearMap.ker (LinearMap.restrict u hR_inv - 1) := by
    rw [LinearMap.mem_ker]; apply Subtype.ext; change u e0v - e0v = 0; rw [sub_eq_zero]; funext β; rw [hu_apply]
    have ht2 : (if h : (β ⟨0, hp.pos⟩).1 + 1 < q + 1 then e0v (Function.update β ⟨0, hp.pos⟩ ⟨(β ⟨0, hp.pos⟩).1 + 1, h⟩ ∘ σ) else 0) = 0 := by
      split_ifs with hlt; · exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val (congrFun h (σ.symm ⟨0, hp.pos⟩)); simp [z0] at this) _; · rfl
    rw [ht2, add_zero]; dsimp only [e0v]; rw [Pi.single_apply, Pi.single_apply]
    simp only [show β ∘ σ = (fun _ ↦ z0) ↔ β = fun _ ↦ z0 from ⟨fun h ↦ funext fun j ↦ by simpa using congrFun h (σ.symm j), fun h ↦ by rw [h]; rfl⟩]
  have hcomp_upd : ∀ (j : Fin p) (r : Fin (q + 1)), Function.update (fun _ ↦ z0) j r ∘ σ = Function.update (fun _ ↦ z0) (σ.symm j) r :=
    fun j r ↦ funext fun l ↦ by
      by_cases hl : l = σ.symm j; · subst hl; simp
      · rw [Function.comp_apply, Function.update_of_ne (fun h ↦ hl (by rw [← h]; simp)), Function.update_of_ne hl]
  let ek : LinearMap.ker (LinearMap.restrict u hR_inv - 1) ≃ₗ[K] K :=
    { toFun := fun v ↦ v.1.1 (fun _ ↦ z0), invFun := fun c ↦ c • ⟨⟨e0v, he0_mem⟩, he0_ker⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ by simp [e0v]
      left_inv := fun v ↦ Subtype.ext <| Subtype.ext <| by
        have huv : u v.1.1 = v.1.1 := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp v.2))
        have hconst : ∀ (r : Fin (q + 1)), r.1 ≠ 0 → ∀ j : Fin p,
            v.1.1 (Function.update (fun _ ↦ z0) j r) = v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) := fun r hr ↦ by
          have hstep : ∀ j : Fin p, j ≠ ⟨0, hp.pos⟩ → v.1.1 (Function.update (fun _ ↦ z0) j r) = v.1.1 (Function.update (fun _ ↦ z0) (σ.symm j) r) :=
            fun j hj ↦ by
              have h1 := congrFun huv (Function.update (fun _ ↦ z0) j r); rw [hu_apply] at h1
              have h0v : (Function.update (fun _ ↦ z0) j r ⟨0, hp.pos⟩).1 = 0 := by rw [Function.update_of_ne (Ne.symm hj)]
              rw [dif_pos (by omega), v.1.2.1 _ (σ.symm ⟨0, hp.pos⟩) (σ.symm j) (fun h ↦ hj (σ.symm.injective h).symm)
                (by simp) (by rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj, Function.update_self]; exact hr),
                add_zero, hcomp_upd] at h1; exact h1.symm
          have hind : ∀ k (hk : k < p), v.1.1 (Function.update (fun _ ↦ z0) ⟨k, hk⟩ r) = v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) := fun k ↦ by
            induction k with | zero => intro _; rfl | succ k ih =>
              intro hkp; rw [hstep ⟨k + 1, hkp⟩ (by simp [Fin.ext_iff]),
                show σ.symm ⟨k + 1, hkp⟩ = ⟨k, by omega⟩ from Fin.ext (by simp [σ, cycPerm_symm_val]), ih (by omega)]
          exact fun j ↦ hind j.1 j.2
        have hvan : ∀ (r : Fin (q + 1)), r.1 ≠ 0 → v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ r) = 0 := fun r hr ↦ by
          have h1 := congrFun huv (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ ⟨r.1 - 1, by have := r.2; omega⟩); rw [hu_apply] at h1
          simp only [Function.update_self, show r.1 - 1 + 1 < q + 1 by have := r.2; omega, ↓reduceDIte, Function.update_idem,
            show (⟨r.1 - 1 + 1, by have := r.2; omega⟩ : Fin (q + 1)) = r from Fin.ext (by dsimp; omega), hcomp_upd] at h1
          have hsame : v.1.1 (Function.update (fun _ ↦ z0) (σ.symm ⟨0, hp.pos⟩) ⟨r.1 - 1, by have := r.2; omega⟩) =
              v.1.1 (Function.update (fun _ ↦ z0) ⟨0, hp.pos⟩ ⟨r.1 - 1, by have := r.2; omega⟩) := by
            by_cases hr1 : r.1 - 1 = 0
            · rw [show (⟨r.1 - 1, by have := r.2; omega⟩ : Fin (q + 1)) = z0 from Fin.ext hr1]; exact congrArg v.1.1 (funext fun _ ↦ by simp [Function.update_apply])
            · exact hconst ⟨r.1 - 1, by have := r.2; omega⟩ hr1 (σ.symm ⟨0, hp.pos⟩)
          rw [hsame, hconst r hr (σ.symm ⟨0, hp.pos⟩)] at h1; exact add_left_cancel (h1.trans (add_zero _).symm)
        conv_rhs => rw [topRsub_reconstruct hp.pos hq v.1.1 v.1.2]
        rw [hvan zq (by omega), zero_smul, add_zero, Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by
          rw [hconst ⟨r.1 + 1, by omega⟩ (Nat.succ_ne_zero _) j, hvan _ (Nat.succ_ne_zero _), zero_smul], add_zero]; rfl }
  rw [ek.finrank_eq, Module.finrank_self]

end PrivateTopLayer

section PrivateLowerLayers
variable {K : Type*} [Field K]

private def aOp (K : Type*) [Field K] {q : ℕ} (hq : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if y.1 = 0 then v ⟨1, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by by_cases h : y.1 = 0 <;> simp [h]
  map_smul' _ _ := funext fun y ↦ by by_cases h : y.1 = 0 <;> simp [h]

private def bOp (K : Type*) [Field K] {q : ℕ} (_ : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if h : 1 ≤ y.1 ∧ y.1 + 1 < q then v ⟨y.1 + 1, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by by_cases h : 1 ≤ y.1 ∧ y.1 + 1 < q <;> simp [h]
  map_smul' _ _ := funext fun y ↦ by by_cases h : 1 ≤ y.1 ∧ y.1 + 1 < q <;> simp [h]

private def cOp (K : Type*) [Field K] {q : ℕ} (_ : 3 ≤ q) : Module.End K (Fin (q + 1) → K) where
  toFun v y := if y.1 = q - 1 then v ⟨q, by omega⟩ else 0
  map_add' _ _ := funext fun y ↦ by by_cases h : y.1 = q - 1 <;> simp [h]
  map_smul' _ _ := funext fun y ↦ by by_cases h : y.1 = q - 1 <;> simp [h]

private lemma shift_eq_aOp_add_bOp_add_cOp {q : ℕ} (hq : 3 ≤ q) : shift K (q + 1) = aOp K hq + bOp K hq + cOp K hq :=
  LinearMap.ext fun v ↦ funext fun y ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, shift_apply_val, aOp, bOp, cOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hy0 : y.1 = 0
    · simp [hy0, show ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) by omega, show y.1 ≠ q - 1 by omega, show y.1 + 1 < q + 1 by omega]
    · by_cases hmid : y.1 + 1 < q
      · simp [hy0, show 1 ≤ y.1 ∧ y.1 + 1 < q by omega, show y.1 ≠ q - 1 by omega, show y.1 + 1 < q + 1 by omega]
      · by_cases hlast : y.1 = q - 1
        · simp only [hy0, ↓reduceIte, show ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) by omega, ↓reduceDIte, zero_add, hlast, show y.1 + 1 < q + 1 by omega]
          exact congrArg v (Fin.ext (by dsimp; omega))
        · simp [hy0, show ¬ (1 ≤ y.1 ∧ y.1 + 1 < q) by omega, hlast, show ¬ (y.1 + 1 < q + 1) by have := y.2; omega]

private def incl12 (K : Type*) [Field K] : (Fin 1 → K) →ₗ[K] (Fin 2 → K) where
  toFun v i := if i = 0 then v 0 else 0
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

private def proj21 (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 1 → K) where
  toFun v _ := v 1; map_add' _ _ := rfl; map_smul' _ _ := rfl

private abbrev suppE (p q : ℕ) (α : Fin p → Fin (q + 1)) : Finset (Fin p) := Finset.univ.filter fun j ↦ (α j).1 = 0 ∨ (α j).1 = q
private abbrev MidSub (p : ℕ) := {S : Finset (Fin p) // S ≠ ∅ ∧ S ≠ Finset.univ}
private abbrev IdxMid (p q : ℕ) := {α : Fin p → Fin (q + 1) // suppE p q α ≠ ∅ ∧ suppE p q α ≠ Finset.univ}
private abbrev toT {q : ℕ} (hq : 3 ≤ q) (t : Fin (q - 1)) : Fin (q + 1) := ⟨t.1 + 1, by omega⟩
private abbrev toE {q : ℕ} (hq : 3 ≤ q) (b : Fin 2) : Fin (q + 1) := if b.1 = 0 then ⟨0, by omega⟩ else ⟨q, by omega⟩
private abbrev fromE {q : ℕ} (y : Fin (q + 1)) : Fin 2 := if y.1 = 0 then 0 else 1

private def extMid (K : Type*) [Field K] (p q : ℕ) : (IdxMid p q → K) →ₗ[K] ((Fin p → Fin (q + 1)) → K) where
  toFun w α := if h : suppE p q α ≠ ∅ ∧ suppE p q α ≠ Finset.univ then w ⟨α, h⟩ else 0
  map_add' _ _ := funext fun α ↦ by by_cases h : suppE p q α ≠ ∅ ∧ suppE p q α ≠ Finset.univ <;> simp [h]
  map_smul' _ _ := funext fun α ↦ by by_cases h : suppE p q α ≠ ∅ ∧ suppE p q α ≠ Finset.univ <;> simp [h]

private def resMid (K : Type*) [Field K] (p q : ℕ) : ((Fin p → Fin (q + 1)) → K) →ₗ[K] (IdxMid p q → K) where
  toFun v x := v x.1; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def blPiConstEquiv {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) (D : Module.End K V) (k : ℕ) :
    BottomLayer (LinearMap.piMap fun _ : Fin p ↦ D) k ≃ₗ[K] (Fin p → BottomLayer D k) :=
  have hs : ∀ i : Fin p, ∀ v : V, LinearMap.single K (fun _ : Fin p ↦ V) i (D v) =
      LinearMap.piMap (fun _ : Fin p ↦ D) (LinearMap.single K (fun _ : Fin p ↦ V) i v) := fun i v ↦
    funext fun j ↦ by by_cases h : j = i <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  LinearEquiv.ofLinearMap (LinearMap.pi fun i ↦ bottomLayerHom _ D (LinearMap.proj i) (fun _ ↦ rfl) k)
    (∑ i : Fin p, (bottomLayerHom D _ (LinearMap.single K _ i) (hs i) k).comp (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · rcases Submodule.Quotient.mk_surjective _ (f j) with ⟨v, hv⟩; rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
        exact congrArg _ (Subtype.ext (Pi.single_eq_same j v.1))
      · intro i _ hij; rcases Submodule.Quotient.mk_surjective _ (f i) with ⟨v, hv⟩
        rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
        exact (show (⟨Pi.single i v.1 j, _⟩ : layerNum D k) = 0 from Subtype.ext (Pi.single_eq_of_ne (Ne.symm hij) v.1)) ▸ Submodule.zero_mem _
      · intro h; exact absurd (Finset.mem_univ j) h)
    (LinearMap.ext fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, bottomLayerHom_mkQ]
      have ht : ∀ i : Fin p, (Submodule.Quotient.mk ⟨Pi.single i (v.1 i), _⟩ : BottomLayer (LinearMap.piMap fun _ : Fin p ↦ D) k) =
          (layerDen _ k).mkQ ⟨Pi.single i (v.1 i), _⟩ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum, Submodule.mkQ_apply]
      refine congrArg _ (Subtype.ext (funext fun j ↦ ?_))
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne (Ne.symm hij) _) (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same])

private lemma blPiConstEquiv_twisted {V : Type*} [AddCommGroup V] [Module K V]
    (p : ℕ) [Fact p.Prime] (D : Module.End K V) (A : Fin p → Module.End K V)
    (hcomm : ∀ t, Commute D (A t)) (hTw : Commute (LinearMap.piMap fun _ : Fin p ↦ D) (twistedCyclicOp K p A))
    (k : ℕ) (z : BottomLayer (LinearMap.piMap fun _ : Fin p ↦ D) k) :
    blPiConstEquiv p D k (bottomLayerMap _ (twistedCyclicOp K p A) hTw k z) =
      twistedCyclicOp K p (fun t ↦ bottomLayerMap D (A t) (hcomm t) k) (blPiConstEquiv p D k z) := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; funext t
  change Submodule.Quotient.mk ⟨twistedCyclicOp K p A v.1 t, _⟩ = _; rw [twistedCyclicOp_apply]; rfl

private lemma theoremT_lower_u_eq_u' (p : ℕ) [Fact p.Prime] [CharP K p] {i k : ℕ} (hq_ge : 3 ≤ p ^ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    let q := p ^ i; let u := tenOp K p (jordanBlock K (q + 1)); let u' := tenOp K p (1 + bOp K hq_ge); let X := u ^ (p * q) - 1
    ∃ hu'_comm : Commute X u', bottomLayerMap X u (commute_pow_sub_one u (p * q)) k = bottomLayerMap X u' hu'_comm k := by
  intro q u u' X; have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos; let h₀ := jordanBlock K (q + 1) ^ q
  have hh₀_apply : ∀ (v : Fin (q + 1) → K) y, h₀ v y = if y.1 = 0 then v y + v ⟨q, by omega⟩ else v y := fun v y ↦ by
    have h := sub_one_pow_prime_pow (K := K) p (jordanBlock K (q + 1)) i; rw [jordanBlock_sub_one] at h
    rw [show h₀ = 1 + shift K (q + 1) ^ q from eq_add_of_sub_eq' h.symm]
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_pow_apply]
    by_cases hy0 : y.1 = 0
    · simp only [show y.1 + q < q + 1 by omega, ↓reduceDIte, hy0, ↓reduceIte]; congr 2; exact Fin.ext (by dsimp; omega)
    · simp [show ¬ (y.1 + q < q + 1) by omega, hy0]
  have hh₀_pow : h₀ ^ p = 1 := by
    rw [show h₀ ^ p = jordanBlock K (q + 1) ^ (p ^ (i + 1)) by dsimp [h₀]; rw [← pow_mul, mul_comm, pow_succ']]
    exact jordanBlock_pow_prime_pow p (by rw [pow_succ']; nlinarith [hp.two_le])
  have hX_eq : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1 := by
    dsimp [X]; rw [tenOp_pow_p_mul]
  let embE : (Fin 2 → K) →ₗ[K] (Fin (q + 1) → K) :=
    { toFun := fun w y ↦ if y.1 = 0 then w 0 else if y.1 = q then w 1 else 0
      map_add' := fun _ _ ↦ funext fun y ↦ by by_cases h0 : y.1 = 0 <;> [skip; by_cases hq : y.1 = q] <;> simp [h0, hq]
      map_smul' := fun _ _ ↦ funext fun y ↦ by by_cases h0 : y.1 = 0 <;> [skip; by_cases hq : y.1 = q] <;> simp [h0, hq] }
  let proj1 : (Fin (q + 1) → K) →ₗ[K] (Fin 1 → K) := { toFun := fun v _ ↦ v ⟨1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projE : (Fin (q + 1) → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ ![v ⟨0, by omega⟩, v ⟨q, by omega⟩]
      map_add' := fun _ _ ↦ funext fun t ↦ by fin_cases t <;> simp
      map_smul' := fun _ _ ↦ funext fun t ↦ by fin_cases t <;> simp }
  let embLast : (Fin 1 → K) →ₗ[K] (Fin (q + 1) → K) :=
    { toFun := fun w y ↦ if y.1 = q - 1 then w 0 else 0
      map_add' := fun _ _ ↦ funext fun y ↦ by by_cases h : y.1 = q - 1 <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun y ↦ by by_cases h : y.1 = q - 1 <;> simp [h] }
  have hembE : ∀ w, embE (jordanBlock K 2 w) = h₀ (embE w) := fun w ↦ funext fun y ↦ by
    rw [hh₀_apply]; by_cases hy0 : y.1 = 0; · simp [embE, hy0, show (q : ℕ) ≠ 0 by omega, jordanBlock, shift]
    · by_cases hyq : y.1 = q <;> simp [embE, hy0, hyq, jordanBlock, shift]
  have hproj1 : ∀ v, proj1 (h₀ v) = jordanBlock K 1 (proj1 v) := fun v ↦ funext fun t ↦ by fin_cases t; simp [proj1, hh₀_apply, jordanBlock, shift]
  have hprojE : ∀ v, projE (h₀ v) = jordanBlock K 2 (projE v) := fun v ↦ funext fun t ↦ by fin_cases t <;> simp [projE, hh₀_apply, show (q : ℕ) ≠ 0 by omega, jordanBlock, shift]
  have hembLast : ∀ w, embLast (jordanBlock K 1 w) = h₀ (embLast w) := fun w ↦ funext fun y ↦ by
    rw [hh₀_apply]; by_cases hy0 : y.1 = 0; · simp [embLast, hy0, show (0 : ℕ) ≠ q - 1 by omega, show (q : ℕ) ≠ q - 1 by omega]
    · by_cases hyl : y.1 = q - 1 <;> simp [embLast, hy0, hyl, jordanBlock, shift]
  have ha_fac : aOp K hq_ge = embE.comp ((incl12 K).comp proj1) := LinearMap.ext fun v ↦ funext fun y ↦ by
    simp only [aOp, embE, incl12, proj1, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hy0 : y.1 = 0; · simp [hy0]; · by_cases hyq : y.1 = q <;> simp [hy0, hyq]
  have hc_fac : cOp K hq_ge = embLast.comp ((proj21 K).comp projE) := LinearMap.ext fun v ↦ funext fun y ↦ by
    simp only [cOp, embLast, proj21, projE, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h : y.1 = q - 1 <;> simp [h]
  have hincl : ∀ x, incl12 K (jordanBlock K 1 x) = jordanBlock K 2 (incl12 K x) := fun _ ↦ funext fun t ↦ by fin_cases t <;> simp [incl12, jordanBlock, shift]
  have hproj : ∀ x, proj21 K (jordanBlock K 2 x) = jordanBlock K 1 (proj21 K x) := fun _ ↦ funext fun t ↦ by fin_cases t; simp [proj21, jordanBlock, shift]
  have hcomm_fac : ∀ φ : Module.End K (Fin (q + 1) → K), (∀ x, φ (h₀ x) = h₀ (φ x)) → Commute X (coordAct ⟨0, hp.pos⟩ φ) := fun φ hφ ↦ by
    rw [hX_eq]; refine (Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_).symm.sub_left (Commute.one_left _)
    by_cases hj : j = ⟨0, hp.pos⟩
    · subst hj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]; exact congrArg _ (LinearMap.ext hφ)
    · exact coordAct_comm (Ne.symm hj) φ h₀
  have ha_comm := hcomm_fac _ fun x ↦ by rw [ha_fac]; simp only [LinearMap.comp_apply, hproj1, hincl, hembE]
  have hc_comm := hcomm_fac _ fun x ↦ by rw [hc_fac]; simp only [LinearMap.comp_apply, hprojE, hproj, hembLast]
  have h1_comm : Commute X (tenOp K p (1 : Module.End K (Fin (q + 1) → K))) := by
    rw [hX_eq]; refine Commute.sub_left ?_ (Commute.one_left _); symm; rw [Commute, SemiconjBy]
    have hconj : ∀ S : Finset (Fin p), tenOp K p 1 * S.noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) =
        (S.map σ.toEmbedding).noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) * tenOp K p 1 := fun S ↦ by
      induction S using Finset.cons_induction with
      | empty => simp [Finset.noncommProd_empty]
      | cons j S hj ih => rw [Finset.map_cons, Finset.noncommProd_cons, Finset.noncommProd_cons, ← mul_assoc, tenOp_one_mul_coordAct, mul_assoc, ih, ← mul_assoc]; rfl
    have hmap : (Finset.univ : Finset (Fin p)).map σ.toEmbedding = Finset.univ := by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]; exact ⟨σ.symm a, Equiv.apply_symm_apply σ a⟩
    have h1 := hconj Finset.univ; rwa [Finset.noncommProd_congr hmap (fun _ _ ↦ rfl) _] at h1
  have hu_split : u = u' + coordAct ⟨0, hp.pos⟩ (aOp K hq_ge) * tenOp K p 1 + coordAct ⟨0, hp.pos⟩ (cOp K hq_ge) * tenOp K p 1 := by
    dsimp only [u, u']; rw [jordanBlock, shift_eq_aOp_add_bOp_add_cOp hq_ge,
      show (1 : Module.End K _) + (aOp K hq_ge + bOp K hq_ge + cOp K hq_ge) = (1 + bOp K hq_ge) + aOp K hq_ge + cOp K hq_ge by abel,
      tenOp_add, tenOp_add, tenOp_eq_coordAct_mul_one p (aOp K hq_ge), tenOp_eq_coordAct_mul_one p (cOp K hq_ge)]
  have hu'_comm : Commute X u' := by
    rw [show u' = u - coordAct ⟨0, hp.pos⟩ (aOp K hq_ge) * tenOp K p 1 - coordAct ⟨0, hp.pos⟩ (cOp K hq_ge) * tenOp K p 1 by rw [hu_split]; abel]
    exact ((commute_pow_sub_one u (p * q)).sub_right (ha_comm.mul_right h1_comm)).sub_right (hc_comm.mul_right h1_comm)
  refine ⟨hu'_comm, ?_⟩
  have ha_zero := bottomLayerHom_coordAct_zero_eq_zero_of_factor p hh₀_pow embE hembE (incl12 K) hincl proj1 hproj1
    (fun w hw hθw ↦ bottomLayerHom_tensor_j12_eq_zero p hw (Or.inl ⟨rfl, rfl⟩) hk1 hkp (incl12 K) hincl hθw)
    X hX_eq (fun v ↦ by rw [← ha_fac]; exact (LinearMap.congr_fun ha_comm.eq v).symm)
  have hc_zero := bottomLayerHom_coordAct_zero_eq_zero_of_factor p hh₀_pow embLast hembLast (proj21 K) hproj projE hprojE
    (fun w hw hθw ↦ bottomLayerHom_tensor_j12_eq_zero p hw (Or.inr ⟨rfl, rfl⟩) hk1 hkp (proj21 K) hproj hθw)
    X hX_eq (fun v ↦ by rw [← hc_fac]; exact (LinearMap.congr_fun hc_comm.eq v).symm)
  rw [← bottomLayerHom_eq_bottomLayerMap, ← bottomLayerHom_eq_bottomLayerMap]
  have hsp : bottomLayerHom X X u (fun v ↦ (LinearMap.congr_fun (commute_pow_sub_one u (p * q)).eq v).symm) k =
      bottomLayerHom X X u' (fun v ↦ (LinearMap.congr_fun hu'_comm.eq v).symm) k +
      (bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (embE.comp ((incl12 K).comp proj1))) _ k).comp
        (bottomLayerHom X X (tenOp K p 1) (fun v ↦ (LinearMap.congr_fun h1_comm.eq v).symm) k) +
      (bottomLayerHom X X (coordAct ⟨0, hp.pos⟩ (embLast.comp ((proj21 K).comp projE))) _ k).comp
        (bottomLayerHom X X (tenOp K p 1) (fun v ↦ (LinearMap.congr_fun h1_comm.eq v).symm) k) := by
    rw [bottomLayerHom_comp, bottomLayerHom_comp, ← bottomLayerHom_add, ← bottomLayerHom_add]
    ext v; simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
    exact congrArg _ (Subtype.ext (by rw [← ha_fac, ← hc_fac]; exact LinearMap.congr_fun hu_split v.1))
  rw [hsp, ha_zero, hc_zero, LinearMap.zero_comp, add_zero, add_zero]

private lemma theoremT_lower_Q_univ (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (c : ℕ) (hc : ¬ p ∣ c)
    (hcomm2 : Commute ((tenOp K p (jordanBlock K 2)) ^ p - 1) (tenOp K p (1 : Module.End K (Fin 2 → K)))) :
    blockCount (bottomLayerMap ((tenOp K p (jordanBlock K 2)) ^ p - 1) (tenOp K p 1) hcomm2 k) c =
      if k = p - 1 then blockCount (jordanBlock K (p - 2)) c else 0 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  let u2 := tenOp K p (jordanBlock K 2); let X2 := u2 ^ p - 1
  have hX2 : X2 = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2)) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1 := by
    dsimp [X2, u2]; rw [tenOp_pow_p]
  have hs2_comm : Commute X2 (coordAct ⟨0, hp.pos⟩ (shift K 2)) := by
    rw [hX2]; refine (Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_).symm.sub_left (Commute.one_left _)
    by_cases hj : j = ⟨0, hp.pos⟩
    · subst hj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul]; congr 1; simp [jordanBlock, mul_add, add_mul]
    · exact coordAct_comm (Ne.symm hj) _ _
  have hs2_zero := bottomLayerHom_coordAct_zero_eq_zero_of_factor p
    (by simpa [pow_one] using jordanBlock_pow_prime_pow (K := K) p (d := 2) (e := 1) (by simpa using hp.two_le))
    LinearMap.id (fun _ ↦ rfl) (shift K 2) (fun _ ↦ by simp [jordanBlock, LinearMap.add_apply, map_add])
    LinearMap.id (fun _ ↦ rfl) (fun _ hw _ ↦ (lemmaZ p hw hk1 hkp).2.2) X2 hX2 (fun v ↦ (LinearMap.congr_fun hs2_comm.eq v).symm)
  have hFk_eq : bottomLayerMap X2 u2 (commute_pow_sub_one u2 p) k = bottomLayerMap X2 (tenOp K p 1) hcomm2 k := by
    rw [← bottomLayerHom_eq_bottomLayerMap, ← bottomLayerHom_eq_bottomLayerMap]
    have hsp : bottomLayerHom X2 X2 u2 (fun v ↦ (LinearMap.congr_fun (commute_pow_sub_one u2 p).eq v).symm) k =
        bottomLayerHom X2 X2 (tenOp K p 1) (fun v ↦ (LinearMap.congr_fun hcomm2.eq v).symm) k +
        (bottomLayerHom X2 X2 (coordAct ⟨0, hp.pos⟩ (LinearMap.id.comp ((shift K 2).comp LinearMap.id))) _ k).comp
          (bottomLayerHom X2 X2 (tenOp K p 1) (fun v ↦ (LinearMap.congr_fun hcomm2.eq v).symm) k) := by
      rw [bottomLayerHom_comp, ← bottomLayerHom_add]; ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      exact congrArg _ (Subtype.ext (by
        change u2 v.1 = tenOp K p 1 v.1 + (coordAct ⟨0, hp.pos⟩ (shift K 2) * tenOp K p 1) v.1
        rw [show u2 = tenOp K p 1 + coordAct ⟨0, hp.pos⟩ (shift K 2) * tenOp K p 1 by
          dsimp [u2]; rw [jordanBlock, tenOp_add, tenOp_eq_coordAct_mul_one p (shift K 2)]]; rfl))
    rw [hsp, hs2_zero, LinearMap.zero_comp, add_zero]
  change blockCount (bottomLayerMap X2 (tenOp K p 1) hcomm2 k) c = _; rw [← hFk_eq]
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h ↦ hc (h ▸ dvd_zero p)
  by_cases hcp : c < p
  · have hu2_nil : (u2 - 1) ^ (p * p ^ 1) = 0 := by
      simpa [pow_succ'] using tenOp_inflation (K := K) p (k := 1) (h := jordanBlock K 2)
        (by rw [jordanBlock_sub_one, pow_one]; exact shift_pow_eq_zero_of_le K hp.two_le)
    have hJm_nil : (jordanBlock K (p ^ 2 - p + 2) - 1) ^ (p * p ^ 1) = 0 := by
      rw [jordanBlock_sub_one, pow_one, ← sq]; exact shift_pow_eq_zero_of_le K (by nlinarith)
    have hnd1 : ¬ p ∣ (p ^ 1 * (k - 1) + c) := fun h ↦ hc (by rw [pow_one] at h; exact (Nat.dvd_add_right (dvd_mul_right p _)).mp h)
    have hnd2 : ¬ p ∣ (p ^ 1 * (k + 1) - c) := fun h ↦ hc (by rw [pow_one] at h; exact (Nat.dvd_sub_iff_right (le_trans hcp.le (Nat.le_mul_of_pos_right p (Nat.succ_pos k))) (dvd_mul_right p _)).mp h)
    rw [blockCount_bottomLayerMap_congr (show X2 = u2 ^ (p ^ 1) - 1 by simp [X2]) _ _ k c,
      blockCount_bottomLayerMap_lt p hu2_nil hk1 (by omega) hc1 (by simpa using hcp),
      tenOp_jordanBlock_two_sameModIp p hp_odd _ hnd1, tenOp_jordanBlock_two_sameModIp p hp_odd _ hnd2,
      ← blockCount_bottomLayerMap_lt p hJm_nil hk1 (by omega) hc1 (by simpa using hcp),
      blockCount_bottomLayerMap_jordanBlock p 1, pow_one]
    have hm : p ^ 2 - p + 2 = (p - 1) * p + 2 := by
      have : p * (p - 1) + p = p ^ 2 := by rw [sq, ← Nat.mul_add_one, Nat.sub_add_cancel hp.one_le]
      rw [mul_comm]; omega
    by_cases hkeq : k = p - 1
    · subst hkeq; rw [if_pos rfl, hm, show (p - 1) * p + 2 - (p - 1 - 1) * p = p + 2 by
        have : (p - 1) * p = (p - 1 - 1) * p + p := by rw [← Nat.add_one_mul, show p - 1 - 1 + 1 = p - 1 by omega]
        omega, Nat.add_sub_cancel_left, min_eq_left (by omega), min_eq_right (by omega)]
    · rw [if_neg hkeq, hm]
      have h1 : (k - 1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.succ_mul] at h1 h2; rw [min_eq_left (by omega), min_eq_left (by omega), Nat.sub_self, blockCount_of_subsingleton]
  · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero (bottomLayerMap_sub_one_pow_eq_zero (commute_pow_sub_one u2 p)
      (by simpa [pow_one] using sub_one_pow_prime_pow (K := K) p u2 1) k) (lt_of_le_of_ne (not_lt.mp hcp) fun h ↦ hc (h ▸ dvd_refl p))]
    split_ifs; · rw [blockCount_jordanBlock K (by omega : 0 < p - 2) c, if_neg (by omega)]; · rfl

private lemma theoremT_lower_Q_mid (p : ℕ) [Fact p.Prime] [CharP K p]
    {i : ℕ} (hq_ge : 3 ≤ p ^ i) (k c : ℕ) (hc : ¬ p ∣ c)
    (X u' : Module.End K ((Fin p → Fin (p ^ i + 1)) → K))
    (hX_eq : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K (p ^ i + 1) ^ (p ^ i)))
      (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1)
    (hu'_eq : u' = tenOp K p (1 + bOp K hq_ge))
    (hsupp_X : ∀ v α, (∀ β, suppE p (p ^ i) β = suppE p (p ^ i) α → v β = 0) → X v α = 0)
    (hsupp_1b : ∀ j v α, (∀ β, suppE p (p ^ i) β = suppE p (p ^ i) α → v β = 0) → coordAct j (1 + bOp K hq_ge) v α = 0)
    (hcomm_1b : ∀ j, Commute X (coordAct j (1 + bOp K hq_ge)))
    (hcommMid : Commute ((resMid K p (p ^ i)).comp (X.comp (extMid K p (p ^ i))))
      ((resMid K p (p ^ i)).comp (u'.comp (extMid K p (p ^ i))))) :
    blockCount (bottomLayerMap ((resMid K p (p ^ i)).comp (X.comp (extMid K p (p ^ i))))
      ((resMid K p (p ^ i)).comp (u'.comp (extMid K p (p ^ i)))) hcommMid k) c = 0 := by
  classical
  have hp : p.Prime := Fact.out; let q := p ^ i; let σ := cycPerm p hp.pos
  let τ : Equiv.Perm (MidSub p) :=
    { toFun := fun S ↦ ⟨S.1.map σ.toEmbedding, fun h ↦ S.2.1 (Finset.map_eq_empty.mp h), fun h ↦ S.2.2 (by
        ext a; simp only [Finset.mem_univ, iff_true]; obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ (σ a)); exact σ.injective hEq ▸ hb)⟩
      invFun := fun S ↦ ⟨S.1.map σ.symm.toEmbedding, fun h ↦ S.2.1 (Finset.map_eq_empty.mp h), fun h ↦ S.2.2 (by
        ext a; simp only [Finset.mem_univ, iff_true]; obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ (σ.symm a)); exact σ.symm.injective hEq ▸ hb)⟩
      left_inv := fun S ↦ Subtype.ext (by ext; simp), right_inv := fun S ↦ Subtype.ext (by ext; simp) }
  have hτ_pow : ∀ m (S : MidSub p), ((τ ^ m) S).1 = S.1.map (σ ^ m).toEmbedding := fun m ↦ by
    induction m with | zero => intro _; ext; simp [Equiv.Perm.one_def] | succ m ih =>
      intro S; rw [pow_succ', Equiv.Perm.mul_apply]; change ((τ ^ m) S).1.map σ.toEmbedding = _; rw [ih]
      ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ', Equiv.Perm.mul_apply]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, rfl⟩ ↦ ⟨b, hb, rfl⟩, fun ⟨b, hb, rfl⟩ ↦ ⟨(σ ^ m) b, ⟨b, hb, rfl⟩, rfl⟩⟩
  have hτp : τ ^ p = 1 := Equiv.ext fun S ↦ Subtype.ext (by rw [hτ_pow, cycPerm_pow_self]; ext; simp [Equiv.Perm.one_def])
  have hfree : ∀ (S : MidSub p) (t : Fin p), 0 < t.1 → (τ ^ t.1) S ≠ S := fun S t ht hfix ↦ by
    have h1 : τ S = S := perm_fix_of_pow_prime_fix hp hτp ht t.2 hfix
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr S.2.1
    have hiter : ∀ m : ℕ, (σ ^ m) a₀ ∈ S.1 := fun m ↦ by
      have hm : (τ ^ m) S = S := by induction m with | zero => simp | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h1]
      rw [← congrArg Subtype.val hm, hτ_pow]; exact Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
    exact S.2.2 (by ext b; simp only [Finset.mem_univ, iff_true]
                    exact (show (σ ^ ((b.1 + p - a₀.1) % p)) a₀ = b from Fin.ext (by
                      rw [cycPerm_pow, Nat.add_mod_mod, show a₀.1 + (b.1 + p - a₀.1) = b.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2])) ▸ hiter _)
  let rel : Setoid (MidSub p) :=
    { r := fun S₁ S₂ ↦ ∃ t : Fin p, (τ ^ t.1) S₁ = S₂
      iseqv :=
        { refl := fun _ ↦ ⟨⟨0, hp.pos⟩, by simp⟩
          symm := fun {S₁ S₂} ⟨t, ht⟩ ↦ ⟨⟨(p - t.1) % p, Nat.mod_lt _ hp.pos⟩, by
            change (τ ^ ((p - t.1) % p)) S₂ = S₁; by_cases ht0 : t.1 = 0
            · rw [ht0, pow_zero] at ht; simp [ht0, ht.symm]
            · rw [Nat.mod_eq_of_lt (by omega : p - t.1 < p), ← ht, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel t.2.le, hτp]; rfl⟩
          trans := fun {S₁ S₂ S₃} ⟨t₁, h1⟩ ⟨t₂, h2⟩ ↦ ⟨⟨(t₁.1 + t₂.1) % p, Nat.mod_lt _ hp.pos⟩, by
            have hmod : τ ^ (t₁.1 + t₂.1) = τ ^ ((t₁.1 + t₂.1) % p) := by
              conv_lhs => rw [← Nat.div_add_mod (t₁.1 + t₂.1) p]; rw [pow_add, pow_mul, hτp, one_pow, one_mul]
            change (τ ^ ((t₁.1 + t₂.1) % p)) S₁ = S₃; rw [← hmod, add_comm, pow_add, Equiv.Perm.mul_apply, h1, h2]⟩ } }
  let Orb := Quotient rel; haveI : Fintype Orb := Quotient.fintype rel
  have huniq : ∀ (S : MidSub p) (t₁ t₂ : Fin p), (τ ^ t₁.1) S = (τ ^ t₂.1) S → t₁ = t₂ := fun S t₁ t₂ hEq ↦ by
    by_contra hne; let d : Fin p := ⟨(t₁.1 + p - t₂.1) % p, Nat.mod_lt _ hp.pos⟩
    have hd0 : 0 < d.1 := by
      have : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h); dsimp [d]
      by_cases hlt : t₂.1 < t₁.1
      · rw [show t₁.1 + p - t₂.1 = (t₁.1 - t₂.1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hpd : τ ^ d.1 * τ ^ t₂.1 = τ ^ t₁.1 := by
      rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod (d.1 + t₂.1) p]
      rw [pow_add, pow_mul, hτp, one_pow, one_mul, show (d.1 + t₂.1) % p = t₁.1 by
        dsimp [d]; rw [Nat.mod_add_mod, show t₁.1 + p - t₂.1 + t₂.1 = t₁.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t₁.2]]
    exact hfree S d hd0 ((τ ^ t₂.1).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hpd, hEq]))
  let Fiber (S : MidSub p) := {α : Fin p → Fin (q + 1) // suppE p q α = S.1}
  have hsupp_comp : ∀ (π : Equiv.Perm (Fin p)) α, suppE p q (α ∘ π) = (suppE p q α).map π.symm.toEmbedding := fun π α ↦ by
    ext l; simp only [suppE, Finset.mem_filter, Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, Function.comp_apply]
    exact ⟨fun h ↦ ⟨π l, h, Equiv.symm_apply_apply π l⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ by simpa using ha⟩
  let sigmaToIdx (s : Σ o : Orb, Fin p × Fiber o.out) : IdxMid p q :=
    ⟨s.2.2.1 ∘ (σ ^ s.2.1.1).symm, by rw [hsupp_comp, Equiv.symm_symm, s.2.2.2, ← hτ_pow]; exact ((τ ^ s.2.1.1) s.1.out).2⟩
  have horb_ex : ∀ S : MidSub p, ∃ t : Fin p, (τ ^ t.1) (Quotient.mk rel S).out = S := fun S ↦ Quotient.exact (Quotient.out_eq (Quotient.mk rel S))
  let idxToSigma (x : IdxMid p q) : Σ o : Orb, Fin p × Fiber o.out :=
    let S : MidSub p := ⟨suppE p q x.1, x.2⟩; let o := Quotient.mk rel S; let t := Classical.choose (horb_ex S)
    ⟨o, t, ⟨x.1 ∘ (σ ^ t.1), by
      rw [hsupp_comp, show suppE p q x.1 = o.out.1.map (σ ^ t.1).toEmbedding by rw [← hτ_pow, Classical.choose_spec (horb_ex S)]]
      ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ by simpa [← hEq] using ha, fun hj ↦ ⟨(σ ^ t.1) j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, Equiv.symm_apply_apply _ _⟩⟩⟩⟩
  have hleft : Function.LeftInverse sigmaToIdx idxToSigma := fun x ↦ Subtype.ext <| funext fun i ↦ by
    change x.1 ((σ ^ _) ((σ ^ _).symm i)) = x.1 i; rw [Equiv.apply_symm_apply]
  have hright : Function.RightInverse sigmaToIdx idxToSigma := fun ⟨o, t, α⟩ ↦ by
    let S : MidSub p := ⟨suppE p q (sigmaToIdx ⟨o, t, α⟩).1, (sigmaToIdx ⟨o, t, α⟩).2⟩
    have hS : S = (τ ^ t.1) o.out := Subtype.ext (by change suppE p q (α.1 ∘ _) = _; rw [hsupp_comp, Equiv.symm_symm, α.2, ← hτ_pow])
    have ho : Quotient.mk rel S = o := (Quotient.sound (rel.iseqv.symm ⟨t, hS.symm⟩)).trans (Quotient.out_eq o)
    refine Sigma.ext ho ?_
    have hp' : ∀ (o' : Orb) (ho' : o' = o) (t' : Fin p) (ht' : (τ ^ t'.1) o'.out = S) hmem,
        HEq (t', (⟨(sigmaToIdx ⟨o, t, α⟩).1 ∘ (σ ^ t'.1), hmem⟩ : Fiber o'.out)) (t, α) := fun o' ho' t' ht' hmem ↦ by
      subst ho'; obtain rfl : t' = t := huniq o'.out t' t (ht'.trans hS); rw [heq_eq_eq]
      exact Prod.ext rfl (Subtype.ext (funext fun i ↦ by change α.1 ((σ ^ t'.1).symm ((σ ^ t'.1) i)) = α.1 i; rw [Equiv.symm_apply_apply]))
    exact hp' (Quotient.mk rel S) ho (Classical.choose (horb_ex S)) (Classical.choose_spec (horb_ex S)) _
  let eMid : (IdxMid p q → K) ≃ₗ[K] (∀ o : Orb, Fin p → Fiber o.out → K) :=
    { toFun := fun v o t α ↦ v (sigmaToIdx ⟨o, t, α⟩), invFun := fun w x ↦ let s := idxToSigma x; w s.1 s.2.1 s.2.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun v ↦ funext fun x ↦ by dsimp; rw [hleft]
      right_inv := fun w ↦ funext fun o ↦ funext fun t ↦ funext fun α ↦ by
        dsimp; have hr := hright ⟨o, t, α⟩; rcases h : idxToSigma (sigmaToIdx ⟨o, t, α⟩) with ⟨o', t', α'⟩; rw [h] at hr; cases hr; rfl }
  let extF (S : MidSub p) : (Fiber S → K) →ₗ[K] ((Fin p → Fin (q + 1)) → K) :=
    { toFun := fun w α ↦ if h : suppE p q α = S.1 then w ⟨α, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun α ↦ by by_cases h : suppE p q α = S.1 <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun α ↦ by by_cases h : suppE p q α = S.1 <;> simp [h] }
  let resF (S : MidSub p) : ((Fin p → Fin (q + 1)) → K) →ₗ[K] (Fiber S → K) := { toFun := fun v x ↦ v x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let resOp (S : MidSub p) (f : Module.End K ((Fin p → Fin (q + 1)) → K)) := (resF S).comp (f.comp (extF S))
  have hres_eq : ∀ (S : MidSub p) (f : Module.End K ((Fin p → Fin (q + 1)) → K)),
      (∀ v α, (∀ β, suppE p q β = suppE p q α → v β = 0) → f v α = 0) → ∀ v (α : Fiber S), f v α.1 = resOp S f (resF S v) α :=
    fun S f hf v α ↦ sub_eq_zero.mp (by rw [← Pi.sub_apply, ← map_sub]; exact hf (v - extF S (resF S v)) α.1 fun β hβ ↦ by simp [extF, resF, hβ.trans α.2])
  let Dorb (S : MidSub p) := resOp S X; let Aop (S : MidSub p) (t : Fin p) := resOp S (coordAct ((σ ^ t.1).symm ⟨0, hp.pos⟩) (1 + bOp K hq_ge))
  have hX_perm : ∀ (π : Equiv.Perm (Fin p)) v α, X v (α ∘ π) = X (fun β ↦ v (β ∘ π)) α := fun π v α ↦ by
    rw [hX_eq]; simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply]; congr 1
    have hpp : ∀ (S : Finset (Fin p)) γ, S.noncommProd (fun j ↦ coordAct j (jordanBlock K (q + 1) ^ q)) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) v (γ ∘ π) =
        (S.map π.toEmbedding).noncommProd (fun j ↦ coordAct j (jordanBlock K (q + 1) ^ q)) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) (fun β ↦ v (β ∘ π)) γ := fun S ↦ by
      induction S using Finset.cons_induction with | empty => intro _; simp [Finset.noncommProd_empty] | cons j S hj ih =>
        intro γ; rw [Finset.map_cons, Finset.noncommProd_cons, Finset.noncommProd_cons, Module.End.mul_apply, Module.End.mul_apply, coordAct_comp_perm]
        exact congrArg (fun w ↦ coordAct (π j) _ w γ) (funext ih)
    have hmap : (Finset.univ : Finset (Fin p)).map π.toEmbedding = Finset.univ := by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]; exact ⟨π.symm a, Equiv.apply_symm_apply π a⟩
    rw [hpp Finset.univ α, Finset.noncommProd_congr hmap (fun _ _ ↦ rfl) _]
  have heMid_X : ∀ v, eMid (resMid K p q (X (extMid K p q v))) =
      LinearMap.piMap (fun o : Orb ↦ LinearMap.piMap fun _ : Fin p ↦ Dorb o.out) (eMid v) := fun v ↦ funext fun o ↦ funext fun t ↦ funext fun α ↦ by
    change X (extMid K p q v) (α.1 ∘ (σ ^ t.1).symm) = Dorb o.out (eMid v o t) α; rw [hX_perm, hres_eq o.out X hsupp_X]
    refine congrArg (Dorb o.out · α) (funext fun β ↦ ?_); change extMid K p q v (sigmaToIdx ⟨o, t, β⟩).1 = _
    simp only [extMid, LinearMap.coe_mk, AddHom.coe_mk, (sigmaToIdx ⟨o, t, β⟩).2, and_self, ↓reduceDIte]; exact congrArg v (Subtype.ext rfl)
  have heMid_u' : ∀ v, eMid (resMid K p q (u' (extMid K p q v))) =
      LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop o.out)) (eMid v) := fun v ↦ funext fun o ↦ funext fun t ↦ funext fun α ↦ by
    have hσ_prev : σ * (σ ^ (σ.symm t).1) = σ ^ t.1 := by
      rw [← pow_succ', cycPerm_symm_val]; by_cases ht0 : t.1 = 0
      · rw [if_pos ht0, ht0, Nat.sub_add_cancel hp.one_le, cycPerm_pow_self, pow_zero]
      · rw [if_neg ht0, Nat.sub_add_cancel (by omega)]
    have hcs : ((σ ^ t.1).symm ∘ σ : Fin p → Fin p) = (σ ^ (σ.symm t).1).symm := funext fun j ↦
      (σ ^ t.1).injective (by rw [Function.comp_apply, Equiv.apply_symm_apply, ← hσ_prev, Equiv.Perm.mul_apply, Equiv.apply_symm_apply])
    change u' (extMid K p q v) (α.1 ∘ (σ ^ t.1).symm) = Aop o.out t (eMid v o (σ.symm t)) α
    rw [hu'_eq, tenOp_eq_coordAct_mul_one, Module.End.mul_apply, coordAct_comp_perm, hres_eq o.out _ (hsupp_1b _)]
    refine congrArg (Aop o.out t · α) (funext fun β ↦ ?_)
    change tenOp K p 1 (extMid K p q v) (β.1 ∘ (σ ^ t.1).symm) = _; rw [tenOp_one_apply, Function.comp_assoc, hcs]
    change extMid K p q v (sigmaToIdx ⟨o, σ.symm t, β⟩).1 = _
    simp only [extMid, LinearMap.coe_mk, AddHom.coe_mk, (sigmaToIdx ⟨o, σ.symm t, β⟩).2, and_self, ↓reduceDIte]; exact congrArg v (Subtype.ext rfl)
  have hcomm_orb : ∀ o : Orb, ∀ t : Fin p, Commute (Dorb o.out) (Aop o.out t) := fun o t ↦ LinearMap.ext fun w ↦ funext fun α ↦ by
    change resOp o.out X (resF o.out (coordAct _ (1 + bOp K hq_ge) (extF o.out w))) α =
      resOp o.out (coordAct _ (1 + bOp K hq_ge)) (resF o.out (X (extF o.out w))) α
    rw [← hres_eq o.out X hsupp_X, ← hres_eq o.out _ (hsupp_1b _)]
    exact congrFun (LinearMap.congr_fun (hcomm_1b ((σ ^ t.1).symm ⟨0, hp.pos⟩)).eq (extF o.out w)) α.1
  have hcomm_tw : ∀ o : Orb, Commute (LinearMap.piMap fun _ : Fin p ↦ Dorb o.out) (twistedCyclicOp K p (Aop o.out)) := fun o ↦
    LinearMap.ext fun w ↦ funext fun t ↦ by simp only [Module.End.mul_apply, LinearMap.piMap_apply, twistedCyclicOp_apply]; exact LinearMap.congr_fun (hcomm_orb o t).eq _
  have hb_pow : bOp K hq_ge ^ q = 0 := by
    have hb_step : ∀ n (v : Fin (q + 1) → K) y, (bOp K hq_ge ^ (n + 1)) v y =
        if h : 1 ≤ y.1 ∧ y.1 + (n + 1) < q then v ⟨y.1 + (n + 1), by omega⟩ else 0 := fun n ↦ by
      induction n with | zero => intro v y; simp [bOp] | succ n ih =>
        intro v y; rw [pow_succ', Module.End.mul_apply]
        change (if h : 1 ≤ y.1 ∧ y.1 + 1 < q then (bOp K hq_ge ^ (n + 1)) v ⟨y.1 + 1, by omega⟩ else 0) = _
        by_cases h1 : 1 ≤ y.1 ∧ y.1 + 1 < q
        · rw [dif_pos h1, ih]; by_cases h2 : 1 ≤ y.1 ∧ y.1 + (n + 2) < q
          · rw [dif_pos (by dsimp; omega), dif_pos h2]; exact congrArg v (Fin.ext (by dsimp; omega))
          · rw [dif_neg (by dsimp; omega), dif_neg h2]
        · rw [dif_neg h1, dif_neg (by omega)]
    exact LinearMap.ext fun v ↦ funext fun y ↦ by rw [show q = (q - 1) + 1 by omega, hb_step]; simp [show ¬ (1 ≤ y.1 ∧ y.1 + (q - 1 + 1) < q) by omega]
  have hu'_pow : (u' - 1) ^ (p * q) = 0 := by
    rw [hu'_eq]; simpa [pow_succ'] using tenOp_inflation (K := K) p (k := i) (h := 1 + bOp K hq_ge) (by simp [hb_pow])
  have huMid_res : ∀ v : (Fin p → Fin (q + 1)) → K, resMid K p q (u' (extMid K p q (resMid K p q v))) = resMid K p q (u' v) := fun v ↦ funext fun x ↦
    sub_eq_zero.mp (by
      rw [← Pi.sub_apply, ← map_sub, hu'_eq, tenOp_eq_coordAct_mul_one, Module.End.mul_apply]
      refine hsupp_1b ⟨0, hp.pos⟩ _ x.1 fun β hβ ↦ ?_; rw [tenOp_one_apply]
      have hmid : suppE p q (β ∘ σ) ≠ ∅ ∧ suppE p q (β ∘ σ) ≠ Finset.univ := by
        rw [hsupp_comp, hβ]; refine ⟨fun h ↦ x.2.1 (Finset.map_eq_empty.mp h), fun h ↦ x.2.2 ?_⟩
        ext a; simp only [Finset.mem_univ, iff_true]; obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ (σ.symm a)); exact σ.symm.injective hEq ▸ hb
      simp [extMid, resMid, hmid])
  have huMid_unip : IsUnipotent ((resMid K p q).comp (u'.comp (extMid K p q))) := by
    let u'mid := (resMid K p q).comp (u'.comp (extMid K p q))
    have hpow : ∀ n w, ((u'mid - 1) ^ n) w = resMid K p q (((u' - 1) ^ n) (extMid K p q w)) := fun n ↦ by
      induction n with | zero => intro w; funext x; simp [extMid, resMid, x.2] | succ n ih =>
        intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        change resMid K p q (u' (extMid K p q (resMid K p q (((u' - 1) ^ n) (extMid K p q w))))) - resMid K p q (((u' - 1) ^ n) (extMid K p q w)) = _
        rw [huMid_res]; rfl
    exact ⟨p * q, LinearMap.ext fun w ↦ by rw [hpow, hu'_pow]; simp⟩
  have hu_orb : ∀ o : Orb, IsUnipotent (twistedCyclicOp K p (Aop o.out)) := fun o ↦ by
    obtain ⟨N, hN⟩ := isUnipotent_conj eMid heMid_u' huMid_unip; refine ⟨N, LinearMap.ext fun w ↦ ?_⟩
    have hpi : ∀ m (F : ∀ o' : Orb, Fin p → Fiber o'.out → K),
        (((LinearMap.piMap (fun o' : Orb ↦ twistedCyclicOp K p (Aop o'.out)) - 1) ^ m) F) o = ((twistedCyclicOp K p (Aop o.out) - 1) ^ m) (F o) := fun m ↦ by
      induction m with | zero => intro _; rfl | succ m ih => intro F; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
    have h0 := congrFun (LinearMap.congr_fun hN (Pi.single o w)) o; rwa [hpi N, Pi.single_eq_same] at h0
  rw [blockCount_bottomLayerMap_conj hcommMid (commute_piMap hcomm_tw) eMid heMid_X heMid_u' k c, blockCount_bottomLayerMap_piMap hcomm_tw]
  exact Finset.sum_eq_zero fun o _ ↦ inIp_of_twistedCyclicOp p (isUnipotent_bottomLayerMap (hcomm_tw o) (hu_orb o) k)
    (fun t ↦ bottomLayerMap (Dorb o.out) (Aop o.out t) (hcomm_orb o t) k)
    (blPiConstEquiv p (Dorb o.out) k) (blPiConstEquiv_twisted p (Dorb o.out) (Aop o.out) (hcomm_orb o) (hcomm_tw o) k) c hc

end PrivateLowerLayers

public section

variable {K : Type*} [Field K]

/-- **Theorem T, Top Layer**: for odd prime `p`, `CharP K p`, and `q = p ^ i` (`i ≥ 1`),
the `p`-th bottom layer of `u = tenOp K p (jordanBlock K (q + 1))` with respect to
`X = u ^ (p * q) - 1` is exact `J_{p * q - p + 2}`. -/
theorem theoremT_top_layer_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    let q := p ^ i; let u := tenOp K p (jordanBlock K (q + 1)); let X := u ^ (p * q) - 1
    blockCount (bottomLayerMap X u (commute_pow_sub_one u (p * q)) p) d = blockCount (jordanBlock K (p * q - p + 2)) d := by
  intro q u X; have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq_ge : 3 ≤ q := le_trans hp3 (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos hi)
  have hu_nil : (u - 1) ^ (p ^ 2 * q) = 0 := by
    have h1 := tenOp_inflation (K := K) p (k := i + 1) (h := jordanBlock K (q + 1))
      (by rw [jordanBlock_sub_one, pow_succ']; exact shift_pow_eq_zero_of_le K (by nlinarith))
    rwa [show p ^ (i + 1 + 1) = p ^ 2 * q by dsimp [q]; rw [pow_succ', pow_succ', sq, mul_assoc]] at h1
  have hXp : X ^ p = 0 := by
    rw [show X = (u - 1) ^ (p * q) by simpa [pow_succ'] using (sub_one_pow_prime_pow (K := K) p u (i + 1)).symm,
      ← pow_mul, show p * q * p = p ^ 2 * q by ring]; exact hu_nil
  obtain ⟨hrg_eq, hdim⟩ := topLayer_range_and_dim (K := K) p hp_odd hi
  have hR_inv : ∀ v ∈ topRsub K p q hp.pos, u v ∈ topRsub K p q hp.pos := fun v hv ↦ by
    rw [← hrg_eq] at hv ⊢; rcases hv with ⟨w, rfl⟩
    exact ⟨u w, by simpa [Module.End.mul_apply] using LinearMap.congr_fun ((commute_pow_sub_one u (p * q)).pow_left (p - 1)).eq w⟩
  let eTop := (bottomLayer_topEquivRange hXp).trans (LinearEquiv.ofEq _ _ hrg_eq)
  have heTop : ∀ z, eTop (bottomLayerMap X u (commute_pow_sub_one u (p * q)) p z) = LinearMap.restrict u hR_inv (eTop z) := fun z ↦
    Subtype.ext (by change (bottomLayer_topEquivRange hXp (bottomLayerMap X u _ p z)).1 = _; rw [bottomLayer_topEquivRange_map]; rfl)
  have huR_unip : IsUnipotent (LinearMap.restrict u hR_inv) := ⟨p ^ 2 * q, LinearMap.ext fun v ↦ Subtype.ext (by
    have hpow : ∀ m (w : topRsub K p q hp.pos), (((LinearMap.restrict u hR_inv - 1) ^ m) w).1 = ((u - 1) ^ m) w.1 := fun m ↦ by
      induction m with | zero => intro _; rfl | succ m ih => intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change u _ - _ = _; rw [ih]; rfl
    rw [hpow, hu_nil]; rfl)⟩
  rw [blockCount_conj _ _ eTop heTop d,
    blockCount_eq_single_of_finrank_ker_eq_one huR_unip (topLayer_finrank_ker_eq_one p hq_ge hR_inv) d,
    hdim, blockCount_jordanBlock K (by have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega); omega) d]

/-- **Theorem T, Lower Layers**: for odd prime `p`, `CharP K p`, `q = p ^ i` (`i ≥ 1`), and
`1 ≤ k ≤ p - 1`, `F_k(tenOp K p (jordanBlock K (q + 1)))` has non-`p`-divisible block counts
`J_{p * q - 1}` at `k = 1`, `J_{p - 2}` at `k = p - 1`, and `0` otherwise. -/
theorem theoremT_lower_layers_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (c : ℕ) (hc : ¬ p ∣ c) :
    let q := p ^ i; let u := tenOp K p (jordanBlock K (q + 1)); let X := u ^ (p * q) - 1
    blockCount (bottomLayerMap X u (commute_pow_sub_one u (p * q)) k) c =
      (if k = 1 then blockCount (jordanBlock K (p * q - 1)) c else 0) +
      (if k = p - 1 then blockCount (jordanBlock K (p - 2)) c else 0) := by
  intro q u X; have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq_ge : 3 ≤ q := le_trans hp3 (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos hi)
  let σ := cycPerm p hp.pos; let h₀ := jordanBlock K (q + 1) ^ q; let u' := tenOp K p (1 + bOp K hq_ge)
  obtain ⟨hu'_comm, hFk_eq⟩ := theoremT_lower_u_eq_u' (K := K) p hq_ge hk1 hkp; rw [hFk_eq]
  have hh₀_eq : h₀ = 1 + shift K (q + 1) ^ q := by
    have h := sub_one_pow_prime_pow (K := K) p (jordanBlock K (q + 1)) i; rw [jordanBlock_sub_one] at h; exact eq_add_of_sub_eq' h.symm
  have hh₀_apply : ∀ (v : Fin (q + 1) → K) y, h₀ v y = if y.1 = 0 then v y + v ⟨q, by omega⟩ else v y := fun v y ↦ by
    rw [hh₀_eq]; simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_pow_apply]
    by_cases hy0 : y.1 = 0
    · simp only [show y.1 + q < q + 1 by omega, ↓reduceDIte, hy0, ↓reduceIte]; congr 2; exact Fin.ext (by dsimp; omega)
    · simp [show ¬ (y.1 + q < q + 1) by omega, hy0]
  have hX_eq : X = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1 := by
    dsimp [X]; rw [tenOp_pow_p_mul]
  have htoE_fromE : ∀ y : Fin (q + 1), (y.1 = 0 ∨ y.1 = q) → toE hq_ge (fromE y) = y := fun y hy ↦ by
    rcases hy with h0 | hq <;> apply Fin.ext; · simp [toE, fromE, h0]; · simp [toE, fromE, show y.1 ≠ 0 by omega, hq]
  have hfromE_toE : ∀ b : Fin 2, fromE (toE hq_ge b) = b := fun b ↦ by fin_cases b <;> simp [toE, fromE, show (q : ℕ) ≠ 0 by omega]
  have htoE_mem : ∀ b : Fin 2, (toE hq_ge b).1 = 0 ∨ (toE hq_ge b).1 = q := fun b ↦ by fin_cases b <;> simp [toE]
  have htoT_not : ∀ t : Fin (q - 1), ¬ ((toT hq_ge t).1 = 0 ∨ (toT hq_ge t).1 = q) := fun t ↦ by dsimp [toT]; omega
  have h1b_T : ∀ (y : Fin (q + 1)) (z : Fin (q - 1)), (1 + bOp K hq_ge) (Pi.single y 1) (toT hq_ge z) =
      if h : 1 ≤ y.1 ∧ y.1 < q then jordanBlock K (q - 1) (Pi.single ⟨y.1 - 1, by omega⟩ 1) z else 0 := fun y z ↦ by
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, bOp, LinearMap.coe_mk, AddHom.coe_mk, jordanBlock, shift_apply_val, Pi.single_apply, toT]
    by_cases hlt : z.1 + 1 < q - 1
    · simp only [show 1 ≤ z.1 + 1 ∧ z.1 + 1 + 1 < q by omega, hlt, ↓reduceDIte]
      by_cases hy : 1 ≤ y.1 ∧ y.1 < q
      · simp only [hy, ↓reduceDIte, show (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) = y ↔ z = ⟨y.1 - 1, by omega⟩ by rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega,
          show (⟨z.1 + 1 + 1, by omega⟩ : Fin (q + 1)) = y ↔ (⟨z.1 + 1, hlt⟩ : Fin (q - 1)) = ⟨y.1 - 1, by omega⟩ by rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega]
      · simp only [hy, ↓reduceDIte, show (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (by have := congrArg Fin.val h; dsimp at this; omega),
          show (⟨z.1 + 1 + 1, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (by have := congrArg Fin.val h; dsimp at this; omega), ↓reduceIte, add_zero]
    · simp only [show ¬ (1 ≤ z.1 + 1 ∧ z.1 + 1 + 1 < q) by omega, hlt, ↓reduceDIte, add_zero]
      by_cases hy : 1 ≤ y.1 ∧ y.1 < q
      · simp only [hy, ↓reduceDIte, show (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) = y ↔ z = ⟨y.1 - 1, by omega⟩ by rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega]
      · simp only [hy, ↓reduceDIte, show (⟨z.1 + 1, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (by have := congrArg Fin.val h; dsimp at this; omega), ↓reduceIte]
  have h1b_E : ∀ (y : Fin (q + 1)) (b : Fin 2), (1 + bOp K hq_ge) (Pi.single y 1) (toE hq_ge b) = if y = toE hq_ge b then 1 else 0 := fun y b ↦ by
    simp only [LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, bOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hnot : ¬ (1 ≤ (toE hq_ge b).1 ∧ (toE hq_ge b).1 + 1 < q) := by fin_cases b <;> simp [toE]
    simp [hnot, Pi.single_apply, eq_comm]
  have hh0_T : ∀ (y : Fin (q + 1)) (z : Fin (q - 1)), h₀ (Pi.single y 1) (toT hq_ge z) = if y = toT hq_ge z then 1 else 0 := fun y z ↦ by
    rw [hh₀_apply]; simp [show (toT hq_ge z).1 ≠ 0 by dsimp [toT]; omega, Pi.single_apply, eq_comm]
  have hh0_E : ∀ (y : Fin (q + 1)) (b : Fin 2), h₀ (Pi.single y 1) (toE hq_ge b) =
      if y.1 = 0 ∨ y.1 = q then jordanBlock K 2 (Pi.single (fromE y) 1) b else 0 := fun y b ↦ by
    have h0q : (⟨0, by omega⟩ : Fin (q + 1)) ≠ ⟨q, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    rw [hh₀_apply]; fin_cases b <;> by_cases hy : y.1 = 0 ∨ y.1 = q
    · rcases hy with h0 | hq <;> [rw [if_pos (Or.inl h0), show y = ⟨0, by omega⟩ from Fin.ext h0]; rw [if_pos (Or.inr hq), show y = ⟨q, by omega⟩ from Fin.ext hq]] <;>
        simp [toE, fromE, show (q : ℕ) ≠ 0 by omega, jordanBlock, shift_apply_val, Pi.single_apply, h0q, h0q.symm]
    · simp [toE, hy, Pi.single_apply, show (⟨0, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (Or.inl (congrArg Fin.val h).symm),
        show (⟨q, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (Or.inr (congrArg Fin.val h).symm)]
    · rcases hy with h0 | hq <;> [rw [if_pos (Or.inl h0), show y = ⟨0, by omega⟩ from Fin.ext h0]; rw [if_pos (Or.inr hq), show y = ⟨q, by omega⟩ from Fin.ext hq]] <;>
        simp [toE, fromE, show (q : ℕ) ≠ 0 by omega, jordanBlock, shift_apply_val, Pi.single_apply, h0q, h0q.symm]
    · simp [toE, hy, show (q : ℕ) ≠ 0 by omega, Pi.single_apply, show (⟨q, by omega⟩ : Fin (q + 1)) ≠ y from fun h ↦ hy (Or.inr (congrArg Fin.val h).symm)]
  have hsupp_coord : ∀ (f : Module.End K (Fin (q + 1) → K)),
      (∀ x y : Fin (q + 1), f (Pi.single y 1) x ≠ 0 → ((y.1 = 0 ∨ y.1 = q) ↔ (x.1 = 0 ∨ x.1 = q))) →
      ∀ j v α, (∀ β, suppE p q β = suppE p q α → v β = 0) → coordAct j f v α = 0 := fun f hf j v α hv ↦ by
    rw [coordAct_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h0 : f (Pi.single y 1) (α j) = 0; · rw [h0, zero_mul]
    · rw [hv (Function.update α j y) (by ext l; simp only [suppE, Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hlj : l = j; · subst hlj; simp [hf (α l) y h0]; · rw [Function.update_of_ne hlj]), mul_zero]
  have hsupp_h0 := hsupp_coord h₀ fun x y hne ↦ by
    by_cases hx : x.1 = 0 ∨ x.1 = q
    · rw [← htoE_fromE x hx, hh0_E] at hne; by_cases hy : y.1 = 0 ∨ y.1 = q <;> simp_all
    · have hto : x = toT hq_ge ⟨x.1 - 1, by have := x.2; omega⟩ := Fin.ext (by dsimp [toT]; omega)
      rw [hto, hh0_T] at hne; have : y = x := by rw [← hto]; by_contra h; exact hne (if_neg h)
      subst this; simp [hx]
  have hsupp_1b := hsupp_coord (1 + bOp K hq_ge) fun x y hne ↦ by
    by_cases hx : x.1 = 0 ∨ x.1 = q
    · rw [← htoE_fromE x hx, h1b_E] at hne; have : y = x := by rw [← htoE_fromE x hx]; by_contra h; exact hne (if_neg h)
      subst this; simp [hx]
    · have hto : x = toT hq_ge ⟨x.1 - 1, by have := x.2; omega⟩ := Fin.ext (by dsimp [toT]; omega)
      rw [hto, h1b_T] at hne; by_cases hy : 1 ≤ y.1 ∧ y.1 < q; · simp [hx, show ¬ (y.1 = 0 ∨ y.1 = q) by omega]; · exact absurd (dif_neg hy) hne
  have hsupp_X : ∀ v α, (∀ β, suppE p q β = suppE p q α → v β = 0) → X v α = 0 := fun v α hv ↦ by
    rw [hX_eq, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply]
    have hprod : ∀ (S : Finset (Fin p)) w γ, (∀ β, suppE p q β = suppE p q γ → w β = 0) →
        S.noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) w γ = 0 := fun S ↦ by
      induction S using Finset.cons_induction with | empty => intro w γ h; simpa [Finset.noncommProd_empty] using h γ rfl
      | cons j S hj ih => intro w γ h; rw [Finset.noncommProd_cons, Module.End.mul_apply]; exact hsupp_h0 j _ γ fun β hβ ↦ ih w β fun δ hδ ↦ h δ (hδ.trans hβ)
    rw [hprod Finset.univ v α hv, hv α rfl, sub_self]
  have hcomm_1b : ∀ j, Commute X (coordAct j (1 + bOp K hq_ge)) := fun j ↦ by
    have h1b_h0 : Commute (1 + bOp K hq_ge) h₀ := by
      have hbh : bOp K hq_ge * (shift K (q + 1) ^ q) = 0 := LinearMap.ext fun v ↦ funext fun y ↦ by
        simp only [Module.End.mul_apply, bOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
        split_ifs with h1; · rw [shift_pow_apply, dif_neg (by dsimp; omega)]; · rfl
      have hhb : (shift K (q + 1) ^ q) * bOp K hq_ge = 0 := LinearMap.ext fun v ↦ funext fun y ↦ by
        simp only [Module.End.mul_apply, shift_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
        split_ifs with h1; · simp [bOp, show ¬ (1 ≤ y.1 + q ∧ y.1 + q + 1 < q) by omega]; · rfl
      rw [hh₀_eq, Commute, SemiconjBy]; simp [mul_add, add_mul, hbh, hhb]
    rw [hX_eq]; refine (Finset.noncommProd_commute _ _ _ _ fun l _ ↦ ?_).symm.sub_left (Commute.one_left _)
    by_cases hlj : l = j; · subst hlj; rw [Commute, SemiconjBy, ← coordAct_mul, ← coordAct_mul, h1b_h0.eq]; · exact coordAct_comm (Ne.symm hlj) _ _
  let toEmpty : (Fin p → Fin (q - 1)) → (Fin p → Fin (q + 1)) := fun γ j ↦ toT hq_ge (γ j)
  let toUniv : (Fin p → Fin 2) → (Fin p → Fin (q + 1)) := fun γ j ↦ toE hq_ge (γ j)
  have hsupp_E : ∀ γ, suppE p q (toEmpty γ) = ∅ := fun γ ↦ by ext j; simp [suppE, toEmpty, htoT_not]
  have hsupp_U : ∀ γ, suppE p q (toUniv γ) = Finset.univ := fun γ ↦ by ext j; simp [suppE, toUniv, htoE_mem]
  let Xmid := (resMid K p q).comp (X.comp (extMid K p q)); let u'mid := (resMid K p q).comp (u'.comp (extMid K p q))
  let eSplit3 : ((Fin p → Fin (q + 1)) → K) ≃ₗ[K] (((Fin p → Fin (q - 1)) → K) × ((Fin p → Fin 2) → K)) × (IdxMid p q → K) :=
    { toFun := fun v ↦ ((fun γ ↦ v (toEmpty γ), fun γ ↦ v (toUniv γ)), resMid K p q v)
      invFun := fun t α ↦ if hE : suppE p q α = ∅ then t.1.1 fun j ↦ ⟨(α j).1 - 1, by
          have : ¬ ((α j).1 = 0 ∨ (α j).1 = q) := fun h ↦ Finset.notMem_empty j (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have := (α j).2; omega⟩
        else if hU : suppE p q α = Finset.univ then t.1.2 fun j ↦ fromE (α j) else t.2 ⟨α, hE, hU⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by
        dsimp only; split_ifs with hE hU
        · exact congrArg v (funext fun j ↦ Fin.ext (by have : ¬ ((α j).1 = 0 ∨ (α j).1 = q) := fun h ↦ Finset.notMem_empty j (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩); dsimp [toEmpty, toT]; omega))
        · exact congrArg v (funext fun j ↦ htoE_fromE (α j) (Finset.mem_filter.mp (show j ∈ suppE p q α by rw [hU]; exact Finset.mem_univ j)).2)
        · rfl
      right_inv := fun ⟨⟨fE, fU⟩, fM⟩ ↦ Prod.ext (Prod.ext (funext fun γ ↦ by simp [hsupp_E]; rfl)
        (funext fun γ ↦ by simp [hsupp_U, Finset.univ_nonempty.ne_empty]; exact congrArg fU (funext fun j ↦ hfromE_toE (γ j)))) (funext fun x ↦ by simp [resMid, x.2.1, x.2.2]) }
  let X2 := (tenOp K p (jordanBlock K 2)) ^ p - 1
  have heSplit3_X : ∀ v, eSplit3 (X v) = LinearMap.prodMap (LinearMap.prodMap (0 : Module.End K ((Fin p → Fin (q - 1)) → K)) X2) Xmid (eSplit3 v) := fun v ↦ by
    refine Prod.ext (Prod.ext (funext fun γ ↦ ?_) (funext fun γ ↦ ?_)) (funext fun x ↦ ?_)
    · change X v (toEmpty γ) = 0; rw [hX_eq, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply]
      have hpid : ∀ (S : Finset (Fin p)) w β, suppE p q β = ∅ →
          S.noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) w β = w β := fun S ↦ by
        induction S using Finset.cons_induction with | empty => intro _ _ _; simp [Finset.noncommProd_empty] | cons j S hj ih =>
          intro w β hβ; rw [Finset.noncommProd_cons, Module.End.mul_apply, coordAct_apply]
          have hnot : ¬ ((β j).1 = 0 ∨ (β j).1 = q) := fun h ↦ Finset.notMem_empty j (hβ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hto : β j = toT hq_ge ⟨(β j).1 - 1, by have := (β j).2; omega⟩ := Fin.ext (by dsimp [toT]; omega)
          rw [Finset.sum_eq_single (β j) (fun _ _ hy ↦ by rw [hto, hh0_T, ← hto, if_neg hy, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
            hto, hh0_T, ← hto, if_pos rfl, one_mul, Function.update_eq_self]; exact ih w β hβ
      rw [hpid Finset.univ v (toEmpty γ) (hsupp_E γ), sub_self]
    · change X v (toUniv γ) = X2 (fun δ ↦ v (toUniv δ)) γ
      rw [hX_eq, show X2 = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j (jordanBlock K 2)) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) - 1 by dsimp [X2]; rw [tenOp_pow_p]]
      simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply]; congr 1
      have hpE : ∀ (S : Finset (Fin p)) δ, S.noncommProd (fun j ↦ coordAct j h₀) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) v (toUniv δ) =
          S.noncommProd (fun j ↦ coordAct j (jordanBlock K 2)) (fun _ _ _ _ hne ↦ coordAct_comm hne _ _) (fun η ↦ v (toUniv η)) δ := fun S ↦ by
        induction S using Finset.cons_induction with | empty => intro _; simp [Finset.noncommProd_empty] | cons j S hj ih =>
          intro δ; rw [Finset.noncommProd_cons, Finset.noncommProd_cons, Module.End.mul_apply, Module.End.mul_apply, coordAct_apply, coordAct_apply]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : Fin (q + 1) ↦ y.1 = 0 ∨ y.1 = q))]
          · symm; refine Finset.sum_bij (fun b _ ↦ toE hq_ge b) (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoE_mem b⟩)
              (fun b₁ _ b₂ _ h ↦ by have := congrArg fromE h; rwa [hfromE_toE, hfromE_toE] at this)
              (fun y hy ↦ ⟨fromE y, Finset.mem_univ _, htoE_fromE y (Finset.mem_filter.mp hy).2⟩) fun b _ ↦ ?_
            change jordanBlock K 2 (Pi.single b 1) (δ j) * _ = h₀ (Pi.single (toE hq_ge b) 1) (toE hq_ge (δ j)) * _
            rw [hh0_E, if_pos (htoE_mem b), hfromE_toE]
            congr 1; rw [show Function.update (toUniv δ) j (toE hq_ge b) = toUniv (Function.update δ j b) from
              funext fun l ↦ by by_cases h : l = j <;> [subst h; skip] <;> simp [toUniv, h], ih]
          · intro y _ hy; change h₀ (Pi.single y 1) (toE hq_ge (δ j)) * _ = 0
            rw [hh0_E, if_neg fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩), zero_mul]
      exact hpE Finset.univ γ
    · change X v x.1 = X (extMid K p q (resMid K p q v)) x.1; rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
      exact hsupp_X _ x.1 fun β hβ ↦ by simp [extMid, resMid, hβ, x.2.1, x.2.2]
  have heSplit3_u' : ∀ v, eSplit3 (u' v) =
      LinearMap.prodMap (LinearMap.prodMap (tenOp K p (jordanBlock K (q - 1))) (tenOp K p (1 : Module.End K (Fin 2 → K)))) u'mid (eSplit3 v) := fun v ↦ by
    refine Prod.ext (Prod.ext (funext fun γ ↦ ?_) (funext fun γ ↦ ?_)) (funext fun x ↦ ?_)
    · change u' v (toEmpty γ) = tenOp K p (jordanBlock K (q - 1)) (fun δ ↦ v (toEmpty δ)) γ
      rw [tenOp_apply, tenOp_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : Fin (q + 1) ↦ 1 ≤ y.1 ∧ y.1 < q))]
      · symm; refine Finset.sum_bij (fun t _ ↦ toT hq_ge t) (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [toT]; omega⟩)
          (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [toT] at this; omega))
          (fun y hy ↦ ⟨⟨y.1 - 1, by have := (Finset.mem_filter.mp hy).2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [toT]; have := (Finset.mem_filter.mp hy).2; omega)⟩) fun t _ ↦ ?_
        change jordanBlock K (q - 1) (Pi.single t 1) (γ ⟨0, hp.pos⟩) * _ = (1 + bOp K hq_ge) (Pi.single (toT hq_ge t) 1) (toT hq_ge (γ ⟨0, hp.pos⟩)) * _
        rw [h1b_T, dif_pos (by dsimp [toT]; omega), show (⟨(toT hq_ge t).1 - 1, by dsimp [toT]; omega⟩ : Fin (q - 1)) = t from Fin.ext (Nat.add_sub_cancel t.1 1)]
        congr 2; funext l; by_cases hl : σ l = ⟨0, hp.pos⟩ <;> simp [Function.comp_apply, hl, toEmpty, σ]
      · intro y _ hy; change (1 + bOp K hq_ge) (Pi.single y 1) (toT hq_ge (γ ⟨0, hp.pos⟩)) * _ = 0
        rw [h1b_T, dif_neg fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩), zero_mul]
    · change u' v (toUniv γ) = tenOp K p 1 (fun δ ↦ v (toUniv δ)) γ
      rw [tenOp_apply, tenOp_one_apply, Finset.sum_eq_single (toE hq_ge (γ ⟨0, hp.pos⟩))
        (fun y _ hy ↦ by change (1 + bOp K hq_ge) (Pi.single y 1) (toE hq_ge _) * _ = 0; rw [h1b_E, if_neg hy, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      change (1 + bOp K hq_ge) (Pi.single (toE hq_ge (γ ⟨0, hp.pos⟩)) 1) (toE hq_ge (γ ⟨0, hp.pos⟩)) * _ = _
      rw [h1b_E, if_pos rfl, one_mul, Function.update_eq_self]; rfl
    · change u' v x.1 = u' (extMid K p q (resMid K p q v)) x.1
      rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub, tenOp_eq_coordAct_mul_one, Module.End.mul_apply]
      refine hsupp_1b ⟨0, hp.pos⟩ _ x.1 fun β hβ ↦ ?_; rw [tenOp_one_apply]
      have hsupp_s : suppE p q (β ∘ σ) = (suppE p q x.1).map σ.symm.toEmbedding := by
        rw [← hβ]; ext l; simp only [suppE, Finset.mem_filter, Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, Function.comp_apply]
        exact ⟨fun h ↦ ⟨σ l, h, Equiv.symm_apply_apply σ l⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ by simpa using ha⟩
      have hmid : suppE p q (β ∘ σ) ≠ ∅ ∧ suppE p q (β ∘ σ) ≠ Finset.univ := by
        rw [hsupp_s]; refine ⟨fun h ↦ x.2.1 (Finset.map_eq_empty.mp h), fun h ↦ x.2.2 ?_⟩
        ext a; simp only [Finset.mem_univ, iff_true]; obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ (σ.symm a)); exact σ.symm.injective hEq ▸ hb
      simp [extMid, resMid, hmid]
  have hcomm0 : Commute (0 : Module.End K ((Fin p → Fin (q - 1)) → K)) (tenOp K p (jordanBlock K (q - 1))) := Commute.zero_left _
  have hcomm2 : Commute X2 (tenOp K p (1 : Module.End K (Fin 2 → K))) := LinearMap.ext fun w ↦ by
    simpa only [Module.End.mul_apply, heSplit3_X, heSplit3_u', eSplit3.apply_symm_apply, LinearMap.prodMap_apply] using
      congrArg (fun t ↦ (eSplit3 t).1.2) (LinearMap.congr_fun hu'_comm.eq (eSplit3.symm ((0, w), 0)))
  have hcommMid : Commute Xmid u'mid := LinearMap.ext fun w ↦ by
    simpa only [Module.End.mul_apply, heSplit3_X, heSplit3_u', eSplit3.apply_symm_apply, LinearMap.prodMap_apply] using
      congrArg (fun t ↦ (eSplit3 t).2) (LinearMap.congr_fun hu'_comm.eq (eSplit3.symm ((0, 0), w)))
  rw [blockCount_bottomLayerMap_conj hu'_comm (commute_prodMap (commute_prodMap hcomm0 hcomm2) hcommMid) eSplit3 heSplit3_X heSplit3_u' k c,
    blockCount_bottomLayerMap_prodMap (commute_prodMap hcomm0 hcomm2) hcommMid, blockCount_bottomLayerMap_prodMap hcomm0 hcomm2]
  have hEmpty : blockCount (bottomLayerMap 0 (tenOp K p (jordanBlock K (q - 1))) hcomm0 k) c =
      if k = 1 then blockCount (jordanBlock K (p * q - 1)) c else 0 := by
    by_cases hk_eq : k = 1
    · subst hk_eq; rw [if_pos rfl, blockCount_conj _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map _ hcomm0) c]
      exact tenHeller_J_sub_one p hp_odd hi c hc
    · rw [if_neg hk_eq]; exact blockCount_bottomLayerMap_zero_of_two_le _ hcomm0 (by omega) c
  rw [hEmpty, theoremT_lower_Q_univ p hp_odd hk1 hkp c hc hcomm2,
    theoremT_lower_Q_mid p hq_ge k c hc X u' hX_eq rfl hsupp_X hsupp_1b hcomm_1b hcommMid, add_zero]

/-- **Theorem T**: for every odd prime `p`, field `K` of characteristic `p`, and `i ≥ 1`
(`q = p ^ i`), `Ten(J_{q + 1}) ≡ J_{p^2 * q - p + 2} ⊕ J_{p * q - 1} (mod I_p)`. -/
theorem theoremT (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) :
    SameModIp p (tenOp K p (jordanBlock K (p ^ i + 1)))
      (LinearMap.prodMap (jordanBlock K (p ^ 2 * p ^ i - p + 2)) (jordanBlock K (p * p ^ i - 1))) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  let q := p ^ i; have hq_ge : 3 ≤ q := le_trans hp3 (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos hi)
  let u := tenOp K p (jordanBlock K (q + 1)); let m₁ := p ^ 2 * q - p + 2; let m₂ := p * q - 1
  let v := LinearMap.prodMap (jordanBlock K m₁) (jordanBlock K m₂)
  have hpi1 : p ^ (i + 1) = p * q := by dsimp [q]; rw [pow_succ']
  have hu_nil : (u - 1) ^ (p * p ^ (i + 1)) = 0 := by
    simpa [pow_succ'] using tenOp_inflation (K := K) p (k := i + 1) (h := jordanBlock K (q + 1))
      (by rw [jordanBlock_sub_one, hpi1]; exact shift_pow_eq_zero_of_le K (by nlinarith))
  have hv_pow_sub : ∀ n : ℕ, (v - 1) ^ n = LinearMap.prodMap (shift K m₁ ^ n) (shift K m₂ ^ n) := fun n ↦ by
    induction n with | zero => ext ⟨_, _⟩ <;> rfl | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext ⟨_, _⟩ <;> simp [v, jordanBlock, LinearMap.prodMap_apply]
  have hv_nil : (v - 1) ^ (p * p ^ (i + 1)) = 0 := by
    rw [hv_pow_sub, show p * p ^ (i + 1) = p ^ 2 * q by rw [hpi1, sq, mul_assoc],
      shift_pow_eq_zero_of_le K (by dsimp [m₁]; nlinarith), shift_pow_eq_zero_of_le K (by dsimp [m₂]; nlinarith)]; ext ⟨_, _⟩ <;> rfl
  refine sameModIp_of_bottomLayer_sameModIp p (i := i + 1) (by omega) hu_nil hv_nil fun c hc1 hcp d hd ↦ ?_
  have hv_pow : v ^ (p ^ (i + 1)) - 1 = LinearMap.prodMap (jordanBlock K m₁ ^ (p ^ (i + 1)) - 1) (jordanBlock K m₂ ^ (p ^ (i + 1)) - 1) := by
    have hpow : ∀ n : ℕ, v ^ n = LinearMap.prodMap (jordanBlock K m₁ ^ n) (jordanBlock K m₂ ^ n) := fun n ↦ by
      induction n with | zero => ext ⟨_, _⟩ <;> rfl | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext ⟨_, _⟩ <;> rfl
    rw [hpow]; ext ⟨_, _⟩ <;> rfl
  rw [blockCount_bottomLayerMap_congr (by rw [hpi1]) _ _ c d,
    blockCount_bottomLayerMap_congr hv_pow _ (commute_prodMap (commute_pow_sub_one _ _) (commute_pow_sub_one _ _)) c d,
    blockCount_bottomLayerMap_prodMap, blockCount_bottomLayerMap_jordanBlock p (i + 1), blockCount_bottomLayerMap_jordanBlock p (i + 1), hpi1]
  have hp_le_pq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  have hm1_sp : m₁ = (p - 1) * (p * q) + (p * q - p + 2) := by
    have : (p - 1) * (p * q) + p * q = p ^ 2 * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le, sq, mul_assoc]
    dsimp [m₁]; omega
  by_cases hceq : c = p
  · subst hceq; rw [theoremT_top_layer_blockCount p hp_odd hi d]
    have h1 : m₁ ≤ p * (p * q) := by rw [show p * (p * q) = p ^ 2 * q by ring]; dsimp [m₁]; nlinarith
    have h2 : m₂ ≤ (p - 1) * (p * q) := by have : p * q ≤ (p - 1) * (p * q) := Nat.le_mul_of_pos_left _ (by omega); dsimp [m₂]; omega
    rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, Nat.sub_eq_zero_of_le (le_trans h2 (Nat.mul_le_mul_right _ (Nat.sub_le p 1))),
      hm1_sp, Nat.add_sub_cancel_left, min_eq_right (by omega), min_eq_right (Nat.zero_le _), Nat.sub_zero, Nat.sub_self, blockCount_of_subsingleton (jordanBlock K 0), add_zero]
  · rw [theoremT_lower_layers_blockCount p hp_odd hi hc1 (by omega) d hd]
    have hL2 : blockCount (jordanBlock K (min (p * q) (m₂ - (c - 1) * (p * q)) - min (p * q) (m₂ - c * (p * q)))) d =
        if c = 1 then blockCount (jordanBlock K (p * q - 1)) d else 0 := by
      by_cases hc1' : c = 1
      · subst hc1'; simp [m₂, Nat.sub_eq_zero_of_le (by omega : p * q - 1 ≤ p * q)]
      · have h1 : m₂ ≤ (c - 1) * (p * q) := by have : p * q ≤ (c - 1) * (p * q) := Nat.le_mul_of_pos_left _ (by omega); dsimp [m₂]; omega
        rw [if_neg hc1', Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le (le_trans h1 (Nat.mul_le_mul_right _ (Nat.sub_le c 1))),
          min_eq_right (Nat.zero_le _), Nat.sub_self, blockCount_of_subsingleton]
    have hL1 : blockCount (jordanBlock K (min (p * q) (m₁ - (c - 1) * (p * q)) - min (p * q) (m₁ - c * (p * q)))) d =
        if c = p - 1 then blockCount (jordanBlock K (p - 2)) d else 0 := by
      by_cases hcp1 : c = p - 1
      · subst hcp1; rw [if_pos rfl, hm1_sp, Nat.add_sub_cancel_left]
        have hsub : (p - 1) * (p * q) + (p * q - p + 2) - (p - 1 - 1) * (p * q) = p * q + (p * q - p + 2) := by
          have : (p - 1) * (p * q) = (p - 1 - 1) * (p * q) + p * q := by rw [← Nat.add_one_mul, show p - 1 - 1 + 1 = p - 1 by omega]
          omega
        rw [hsub, min_eq_left (by omega), min_eq_right (by omega), show p * q - (p * q - p + 2) = p - 2 by omega]
      · rw [if_neg hcp1, hm1_sp]
        have h1 : (c - 1 + 1) * (p * q) ≤ (p - 1) * (p * q) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (c + 1) * (p * q) ≤ (p - 1) * (p * q) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1 h2; rw [min_eq_left (by omega), min_eq_left (by omega), Nat.sub_self, blockCount_of_subsingleton]
    rw [hL1, hL2, add_comm]

/-- **Even-parity corollary of Theorem T**: every non-`p`-divisible Jordan block of
`tenOp K p (jordanBlock K (p ^ i + 1))` has even size. -/
theorem theoremT_even_parity (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) (d : ℕ) (hd_ndvd : ¬ p ∣ d) (hd_odd : Odd d) :
    blockCount (tenOp K p (jordanBlock K (p ^ i + 1))) d = 0 := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq_pos : 0 < p ^ i := pow_pos hp.pos i
  have hm1_ev : Even (p ^ 2 * p ^ i - p + 2) := by
    obtain ⟨a, ha⟩ := hp_odd.pow.mul (hp_odd.pow (n := i)); obtain ⟨b, hb⟩ := hp_odd
    have : p ≤ p ^ 2 * p ^ i := by nlinarith; exact ⟨a - b + 1, by omega⟩
  have hm2_ev : Even (p * p ^ i - 1) := by obtain ⟨a, ha⟩ := hp_odd.mul (hp_odd.pow (n := i)); exact ⟨a, by omega⟩
  rw [theoremT p hp_odd hi d hd_ndvd, blockCount_prodMap,
    blockCount_jordanBlock K (by have : p ≤ p ^ 2 * p ^ i := by nlinarith; omega) d,
    blockCount_jordanBlock K (by have : 2 ≤ p * p ^ i := by nlinarith; omega) d]
  simp [show d ≠ p ^ 2 * p ^ i - p + 2 from fun h ↦ (Nat.not_even_iff_odd.mpr hd_odd) (h ▸ hm1_ev),
    show d ≠ p * p ^ i - 1 from fun h ↦ (Nat.not_even_iff_odd.mpr hd_odd) (h ▸ hm2_ev)]

end

end OddPJordan
