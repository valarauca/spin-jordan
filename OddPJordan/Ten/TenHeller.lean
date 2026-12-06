module

public import JordanCore.Orbit
public import Mathlib.Data.Finset.NoncommProd
import JordanCore.TensorJordan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # OddPJordan.Ten.TenHeller
Concrete cyclic tensor induction `tenOp`, conjugacy invariance (`tenOpConjEquiv`, `tenOp_conj`),
Inflation Lemma (`tenOp_inflation`), prime-power freeness (`tenOp_jordanBlock_prime_pow_free`),
and the Ten–Heller Lemma for `J_{p^i - 1}` (`tenHeller_J_sub_one_blockCount`, `tenHeller_J_sub_one`). -/

namespace OddPJordan

open Module JordanCore
open scoped BigOperators TensorProduct

section PrivateHelpers
variable {K : Type*} [Field K]

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → K) :
    v = ∑ i : ι, v i • Pi.single i (1 : K) := by funext x; simp [Finset.sum_apply, Pi.single_apply]

private lemma noncommProd_pow {α M : Type*} [Monoid M] [DecidableEq α] (S : Finset α) (f : α → M)
    (hcomm : (S : Set α).Pairwise (Function.onFun Commute f)) (k : ℕ) :
    S.noncommProd f hcomm ^ k = S.noncommProd (fun a ↦ f a ^ k) (fun _ ha _ hb hne ↦ (hcomm ha hb hne).pow_pow k k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hca := Finset.noncommProd_commute s f hs (f a) fun x hx ↦
      hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a s)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) (fun h ↦ ha (h ▸ hx))
    rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha, Finset.noncommProd_insert_of_notMem s a (fun x ↦ f x ^ k) _ ha, hca.mul_pow, ih hs]

private lemma noncommProd_map_eq {α β M : Type*} [Monoid M] [DecidableEq α] [DecidableEq β] (S : Finset α) (e : α ↪ β) (f : β → M)
    (hcomm : ((S.map e : Finset β) : Set β).Pairwise (Function.onFun Commute f)) :
    (S.map e).noncommProd f hcomm = S.noncommProd (f ∘ e) (fun _ ha _ hb hne ↦
      hcomm (Finset.mem_coe.mpr (Finset.mem_map_of_mem e ha)) (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hb)) (e.injective.ne hne)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.map_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [Finset.mem_map, ha]), Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]; rfl

private lemma mul_prefixProd_eq_univ_noncommProd {p : ℕ} (hp : 0 < p) {W : Type*} [AddCommGroup W] [Module K W]
    (A : Fin p → Module.End K W) (hcomm : (Set.univ : Set (Fin p)).Pairwise (Function.onFun Commute A)) :
    A ⟨0, hp⟩ * prefixProd A (p - 1) (Nat.sub_lt hp Nat.one_pos) =
      Finset.univ.noncommProd A (fun _ _ _ _ hne ↦ hcomm (Set.mem_univ _) (Set.mem_univ _) hne) := by
  have hpre : ∀ k (hk : k < p), prefixProd A k hk = (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k).noncommProd A
      (fun _ _ _ _ hne ↦ hcomm (Set.mem_univ _) (Set.mem_univ _) hne) := fun k ↦ by
    induction k with
    | zero => intro _; simp only [prefixProd]; rw [Finset.noncommProd_congr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega) (fun _ _ ↦ rfl), Finset.noncommProd_empty]
    | succ k ih =>
      intro hk; simp only [prefixProd]
      have hins : (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k + 1) = insert ⟨k + 1, hk⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [Finset.noncommProd_congr hins (fun _ _ ↦ rfl), Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp), ih (by omega)]
  rw [hpre (p - 1) (Nat.sub_lt hp Nat.one_pos)]
  have huniv : (Finset.univ : Finset (Fin p)) = insert ⟨0, hp⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ p - 1) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]; have := j.2; omega
  rw [Finset.noncommProd_congr huniv (fun _ _ ↦ rfl), Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp)]

/-! ### Multi-factor tensor linear map `tenProdFam` -/
private def tenProdFam {p : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : Fin p → (I → K) →ₗ[K] (J → K)) : ((Fin p → I) → K) →ₗ[K] ((Fin p → J) → K) where
  toFun v β := ∑ α : Fin p → I, (∏ j : Fin p, e j (Pi.single (α j) 1) (β j)) * v α
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tenProdFam_id {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] :
    tenProdFam (K := K) (p := p) (fun _ ↦ (1 : Module.End K (I → K))) = 1 :=
  LinearMap.ext fun v ↦ funext fun β ↦ by
    change ∑ α : Fin p → I, (∏ j : Fin p, Pi.single (α j) (1 : K) (β j)) * v α = v β
    rw [Finset.sum_eq_single β (fun α _ hne ↦ by obtain ⟨j, hj⟩ := Function.ne_iff.mp hne; rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne (Ne.symm hj)), zero_mul]) (fun h ↦ absurd (Finset.mem_univ β) h)]; simp

private lemma tenProdFam_comp {p : ℕ} {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (e₂ : Fin p → (J → K) →ₗ[K] (L → K)) (e₁ : Fin p → (I → K) →ₗ[K] (J → K)) :
    tenProdFam (fun j ↦ (e₂ j).comp (e₁ j)) = (tenProdFam e₂).comp (tenProdFam e₁) :=
  LinearMap.ext fun v ↦ funext fun γ ↦ by
    change ∑ α : Fin p → I, (∏ j : Fin p, e₂ j (e₁ j (Pi.single (α j) 1)) (γ j)) * v α =
      ∑ β : Fin p → J, (∏ j : Fin p, e₂ j (Pi.single (β j) 1) (γ j)) * (∑ α : Fin p → I, (∏ j : Fin p, e₁ j (Pi.single (α j) 1) (β j)) * v α)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hc : ∀ j : Fin p, e₂ j (e₁ j (Pi.single (α j) 1)) (γ j) = ∑ y : J, e₂ j (Pi.single y 1) (γ j) * e₁ j (Pi.single (α j) 1) y := fun j ↦ by
      conv_lhs => rw [pi_eq_sum_single (e₁ j (Pi.single (α j) 1)), map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hc, Fintype.prod_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring

private lemma coordAct_eq_tenProdFam {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (j₀ : Fin p) (h : Module.End K (I → K)) :
    coordAct j₀ h = tenProdFam (fun j : Fin p ↦ if j = j₀ then h else 1) :=
  LinearMap.ext fun v ↦ funext fun β ↦ by
    rw [coordAct_apply]; symm; change ∑ α : Fin p → I, (∏ j : Fin p, (if j = j₀ then h else 1) (Pi.single (α j) 1) (β j)) * v α = _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update β j₀)))]
    · rw [Finset.sum_image fun _ _ _ _ hxy ↦ by simpa using congr_fun hxy j₀]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.prod_eq_single j₀ (fun j _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp
    · intro α _ hnot
      have hex : ∃ j : Fin p, j ≠ j₀ ∧ α j ≠ β j := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_image.mpr ⟨α j₀, Finset.mem_univ _, funext fun j ↦ by by_cases hj : j = j₀; · subst hj; simp; · simp [hj, hall j hj]⟩)
      obtain ⟨j, hjne, hαj⟩ := hex; rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjne, Pi.single_eq_of_ne (Ne.symm hαj)]), zero_mul]

private lemma tenProdFam_const_cycShift {p : ℕ} (hp : 0 < p) {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : (I → K) →ₗ[K] (J → K)) (v : (Fin p → I) → K) :
    tenProdFam (fun _ : Fin p ↦ e) (fun α ↦ v (α ∘ cycPerm p hp)) = fun β ↦ tenProdFam (fun _ : Fin p ↦ e) v (β ∘ cycPerm p hp) := by
  let σ := cycPerm p hp
  let pT : (Fin p → I) ≃ (Fin p → I) := ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  funext β; change ∑ α : Fin p → I, (∏ j, e (Pi.single (α j) 1) (β j)) * v (pT α) = ∑ α : Fin p → I, (∏ j, e (Pi.single (α j) 1) (β (σ j))) * v α
  rw [← Equiv.sum_comp pT]; exact Finset.sum_congr rfl fun α _ ↦ congrArg (· * v (pT α))
    (Fintype.prod_equiv σ (fun j ↦ e (Pi.single (α j) 1) (β j)) (fun j ↦ e (Pi.single (α (σ j)) 1) (β (σ j))) fun _ ↦ rfl).symm

/-! ### Dependent coordinate action and prime-power freeness of its product -/
private def depAct {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f : Module.End K (Fin (d j) → K)) : Module.End K ((∀ i : ι, Fin (d i)) → K) where
  toFun v α := ∑ x : Fin (d j), f (Pi.single x 1) (α j) * v (Function.update α j x)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma depAct_one {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) : depAct (K := K) d j 1 = 1 :=
  LinearMap.ext fun _ ↦ funext fun α ↦ by
    change ∑ x : Fin (d j), Pi.single x (1 : K) (α j) * _ = _
    rw [Finset.sum_eq_single (α j) (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma depAct_mul {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (a b : Module.End K (Fin (d j) → K)) :
    depAct d j (a * b) = depAct d j a * depAct d j b :=
  LinearMap.ext fun v ↦ funext fun α ↦ by
    change ∑ x, a (b (Pi.single x 1)) (α j) * v (Function.update α j x) =
      ∑ y, a (Pi.single y 1) (α j) * ∑ x, b (Pi.single x 1) (Function.update α j y j) * v (Function.update (Function.update α j y) j x)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hab : a (b (Pi.single x 1)) (α j) = ∑ y, b (Pi.single x 1) y * a (Pi.single y 1) (α j) := by
      conv_lhs => rw [pi_eq_sum_single (b (Pi.single x 1)), map_sum]; simp [Finset.sum_apply]
    rw [hab, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Function.update_idem, Function.update_self]; ring

private lemma depAct_pow {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f : Module.End K (Fin (d j) → K)) (n : ℕ) :
    depAct d j (f ^ n) = depAct d j f ^ n := by induction n with | zero => simp [depAct_one] | succ n ih => rw [pow_succ, pow_succ, depAct_mul, ih]

private lemma depAct_comm {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {j₁ j₂ : ι} (hne : j₁ ≠ j₂)
    (f : Module.End K (Fin (d j₁) → K)) (g : Module.End K (Fin (d j₂) → K)) : Commute (depAct d j₁ f) (depAct d j₂ g) := by
  rw [Commute, SemiconjBy]; refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
  change ∑ x, f (Pi.single x 1) _ * ∑ y, g (Pi.single y 1) _ * _ = ∑ y, g (Pi.single y 1) _ * ∑ x, f (Pi.single x 1) _ * _
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]; ring

private lemma depAct_pairwise {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (f : ∀ j : ι, Module.End K (Fin (d j) → K)) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun j ↦ depAct d j (f j)) := fun _ _ _ _ hne ↦ depAct_comm d hne _ _

private lemma blockCount_depAct_prod_free (p : ℕ) [Fact p.Prime] [CharP K p] (d : Fin p → ℕ) (j₀ : Fin p) (r : ℕ)
    (hd0 : d j₀ = p ^ r) (hd_le : ∀ j, d j ≤ p ^ r) :
    let F := Finset.univ.noncommProd (fun j : Fin p ↦ depAct (K := K) d j (jordanBlock K (d j))) (depAct_pairwise d _ _)
    ((F - 1) ^ (p ^ r) = 0) ∧ ∀ c, c ≠ p ^ r → blockCount F c = 0 := by
  intro F; let R := {j : Fin p // j ≠ j₀}; let dR : R → ℕ := fun j ↦ d j.1
  let idxE : (∀ i : Fin p, Fin (d i)) ≃ Fin (d j₀) × (∀ j : R, Fin (dR j)) :=
    ⟨fun α ↦ (α j₀, fun j ↦ α j.1), fun x i ↦ if h : i = j₀ then h.symm ▸ x.1 else x.2 ⟨i, h⟩,
     fun α ↦ funext fun i ↦ by by_cases h : i = j₀; · subst h; rfl; · simp [h],
     fun x ↦ Prod.ext (by simp) (funext fun ⟨_, hi⟩ ↦ by simp [hi])⟩
  let eSplit : ((∀ i : Fin p, Fin (d i)) → K) ≃ₗ[K] (Fin (d j₀) × (∀ j : R, Fin (dR j)) → K) :=
    { toFun := fun v x ↦ v (idxE.symm x), invFun := fun w α ↦ w (idxE α), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ congrArg v (idxE.left_inv α), right_inv := fun w ↦ funext fun x ↦ congrArg w (idxE.right_inv x) }
  let g : Module.End K ((∀ j : R, Fin (dR j)) → K) := Finset.univ.noncommProd (fun j : R ↦ depAct dR j (jordanBlock K (dR j))) (depAct_pairwise dR _ _)
  have hg_pow : g ^ (p ^ r) = 1 := by rw [noncommProd_pow, Finset.noncommProd_eq_pow_card _ _ _ 1 fun j _ ↦ by rw [← depAct_pow, jordanBlock_pow_prime_pow p (hd_le j.1), depAct_one], one_pow]
  have hF_pow : F ^ (p ^ r) = 1 := by rw [noncommProd_pow, Finset.noncommProd_eq_pow_card _ _ _ 1 fun j _ ↦ by rw [← depAct_pow, jordanBlock_pow_prime_pow p (hd_le j), depAct_one], one_pow]
  have hp1 : ∀ (h : Module.End K ((∀ j : R, Fin (dR j)) → K)) w a b, prodFunOp (1 : Module.End K (Fin (d j₀) → K)) h w (a, b) = h (fun y ↦ w (a, y)) b := fun h w a b ↦ by
    rw [prodFunOp_apply, Finset.sum_eq_single a (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun h ↦ absurd (Finset.mem_univ a) h)]
    conv_rhs => rw [pi_eq_sum_single (fun y ↦ w (a, y)), map_sum]
    simp only [Module.End.one_apply, Pi.single_eq_same, one_mul, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpmul : ∀ (f₁ f₂ : Module.End K (Fin (d j₀) → K)) (g₁ g₂ : Module.End K ((∀ j : R, Fin (dR j)) → K)), prodFunOp f₁ g₁ * prodFunOp f₂ g₂ = prodFunOp (f₁ * f₂) (g₁ * g₂) :=
    fun f₁ f₂ g₁ g₂ ↦ LinearMap.ext fun v ↦ (prodFunEquivTensor K (Fin (d j₀)) (∀ j : R, Fin (dR j))).injective <| by
      simp only [Module.End.mul_apply, prodFunEquivTensor_map]; exact LinearMap.congr_fun (TensorProduct.map_comp f₁ f₂ g₁ g₂).symm _
  have heSplit_0 : ∀ f v, eSplit (depAct d j₀ f v) = prodFunOp f 1 (eSplit v) := fun f v ↦ funext fun ⟨a, b⟩ ↦ by
    rw [prodFunOp_apply]; change ∑ x, f (Pi.single x 1) (idxE.symm (a, b) j₀) * v (Function.update (idxE.symm (a, b)) j₀ x) = _
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single b (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp only [Module.End.one_apply, Pi.single_eq_same, mul_one, idxE, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    congr 2; funext i; by_cases hi : i = j₀; · subst hi; simp; · simp [hi]
  have heSplit_R : ∀ (j : R) f v, eSplit (depAct d j.1 f v) = prodFunOp 1 (depAct dR j f) (eSplit v) := fun j f v ↦ funext fun ⟨a, b⟩ ↦ by
    rw [hp1]; change ∑ x, f (Pi.single x 1) (idxE.symm (a, b) j.1) * v (Function.update (idxE.symm (a, b)) j.1 x) = ∑ x, f (Pi.single x 1) (b j) * v (idxE.symm (a, Function.update b j x))
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [show idxE.symm (a, b) j.1 = b j by simp [idxE, j.2]]
    congr 2; funext i; by_cases hij : i = j.1
    · subst hij; simp [idxE, j.2]
    · by_cases hi0 : i = j₀; · subst hi0; simp [idxE, hij]; · simp [idxE, hij, hi0, show (⟨i, hi0⟩ : R) ≠ j from fun h ↦ hij (congrArg Subtype.val h)]
  have heSplit_rest : ∀ (S : Finset R) v, eSplit ((S.map ⟨Subtype.val, Subtype.val_injective⟩).noncommProd (fun j ↦ depAct d j (jordanBlock K (d j)))
      (depAct_pairwise d _ _) v) = prodFunOp 1 (S.noncommProd (fun j ↦ depAct dR j (jordanBlock K (dR j))) (depAct_pairwise dR _ _)) (eSplit v) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro v; funext ⟨_, _⟩; rw [Finset.map_empty, Finset.noncommProd_empty, Finset.noncommProd_empty, hp1]; rfl
    | @insert a s ha ih => intro v; rw [Finset.map_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [Finset.mem_map, ha]), Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply, heSplit_R, ih, ← Module.End.mul_apply, hpmul, one_mul]
  have heSplit_F : ∀ v, eSplit (F v) = prodFunOp (jordanBlock K (d j₀)) g (eSplit v) := fun v ↦ by
    have huniv : (Finset.univ : Finset (Fin p)) = insert j₀ (Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, Function.Embedding.coeFn_mk, Subtype.exists, true_iff]
      exact if h : j = j₀ then Or.inl h else Or.inr ⟨j, h, rfl⟩
    dsimp only [F]; rw [Finset.noncommProd_congr huniv (fun _ _ ↦ rfl), Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp), Module.End.mul_apply, heSplit_0, heSplit_rest, ← Module.End.mul_apply, hpmul, mul_one, one_mul]
  let e0 : (Fin (d j₀) → K) ≃ₗ[K] (Fin (p ^ r) → K) :=
    { toFun := fun v k ↦ v (k.cast hd0.symm), invFun := fun v k ↦ v (k.cast hd0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ funext fun _ ↦ rfl, right_inv := fun _ ↦ funext fun _ ↦ rfl }
  have he0 : ∀ v, e0 (jordanBlock K (d j₀) v) = jordanBlock K (p ^ r) (e0 v) := fun v ↦ funext fun k ↦ by
    simp only [e0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val, Fin.val_cast]
    split_ifs <;> first | (congr 2; exact Fin.ext rfl) | omega
  let eAll := (eSplit.trans (prodFunEquivTensor K (Fin (d j₀)) (∀ j : R, Fin (dR j)))).trans (TensorProduct.congr e0 (LinearEquiv.refl K _))
  have heAll : ∀ v, eAll (F v) = TensorProduct.map (jordanBlock K (p ^ r)) g (eAll v) := fun v ↦ by
    simp only [eAll, LinearEquiv.trans_apply, heSplit_F, prodFunEquivTensor_map]
    generalize prodFunEquivTensor K (Fin (d j₀)) (∀ j : R, Fin (dR j)) (eSplit v) = z
    induction z using TensorProduct.inductionOn with | tmul _ _ => simp [he0] | add _ _ hx hy => simp [map_add, hx, hy]
  refine ⟨by rw [sub_one_pow_prime_pow p F r, hF_pow, sub_self], fun c hc ↦ ?_⟩
  rw [blockCount_conj F _ eAll heAll c, blockCount_tensor_jordanBlock_prime_pow p r hg_pow c, if_neg hc]

/-! ### Koszul complex for `0 → J_{q-1} → J_q → K → 0` -/
private lemma jordanBlock_top_zero {q : ℕ} (hq2 : 2 ≤ q) (y z : Fin q) (hy : y.1 < q - 1) (hz : z.1 = q - 1) :
    jordanBlock K q (Pi.single y 1) z = 0 := by
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val, show ¬ (z.1 + 1 < q) by omega, ↓reduceDIte, add_zero]
  exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; omega)

private lemma jordanBlock_sub_eq {q : ℕ} (hq2 : 2 ≤ q) (y z : Fin (q - 1)) :
    jordanBlock K q (Pi.single (⟨y.1, by omega⟩ : Fin q) 1) ⟨z.1, by omega⟩ = jordanBlock K (q - 1) (Pi.single y 1) z := by
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val]; congr 1
  · rw [Pi.single_apply, Pi.single_apply]; simp only [Fin.ext_iff]
  · by_cases hlt : z.1 + 1 < q - 1
    · simp only [hlt, show z.1 + 1 < q by omega, ↓reduceDIte]; rw [Pi.single_apply, Pi.single_apply]; simp only [Fin.ext_iff]
    · simp only [hlt, ↓reduceDIte]; split_ifs with hltq; · exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega); · rfl

private lemma jordanBlock_fin_cast {m n : ℕ} (h : m = n) (y z : Fin m) :
    jordanBlock K m (Pi.single y 1) z = jordanBlock K n (Pi.single (y.cast h) 1) (z.cast h) := by subst h; rfl

private abbrev koszulIdx (p q r : ℕ) := {pS : Finset (Fin p) × (Fin p → Fin q) // pS.1.card = r ∧ ∀ j ∈ pS.1, (pS.2 j).1 < q - 1}

private def mkKIns {p q r : ℕ} (x : koszulIdx p q r) (j : Fin p) (hj : j ∉ x.1.1) (hlt : (x.1.2 j).1 < q - 1) : koszulIdx p q (r + 1) :=
  ⟨(insert j x.1.1, x.1.2), ⟨by rw [Finset.card_insert_of_notMem hj, x.2.1], fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hlt) (x.2.2 i)⟩⟩

private def mkKShift {p q r : ℕ} (hp : 0 < p) (x : koszulIdx p q r) (y : Fin q) (hy : (⟨0, hp⟩ : Fin p) ∈ x.1.1 → y.1 < q - 1) : koszulIdx p q r :=
  let σ := cycPerm p hp
  ⟨(x.1.1.map σ.symm.toEmbedding, Function.update x.1.2 ⟨0, hp⟩ y ∘ σ),
    ⟨by simp [x.2.1], fun j hj ↦ by
      have hσj : σ j ∈ x.1.1 := by obtain ⟨a, ha, h⟩ := Finset.mem_map.mp hj; rw [← h]; simpa using ha
      by_cases h0 : σ j = ⟨0, hp⟩
      · simp only [Function.comp_apply, h0, Function.update_self]; exact hy (h0 ▸ hσj)
      · simp only [Function.comp_apply, Function.update_of_ne h0]; exact x.2.2 (σ j) hσj⟩⟩

private def koszulOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (q r : ℕ) : Module.End K (koszulIdx p q r → K) where
  toFun v x := (if (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p) ∈ x.1.1 then (-1 : K) ^ (r - 1) else 1) *
    ∑ y : Fin q, jordanBlock K q (Pi.single y 1) (x.1.2 ⟨0, (Fact.out : p.Prime).pos⟩) *
      if hy : (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p) ∈ x.1.1 → y.1 < q - 1 then v (mkKShift (Fact.out : p.Prime).pos x y hy) else 0
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private def koszulDiff (K : Type*) [Field K] (p q r : ℕ) : (koszulIdx p q (r + 1) → K) →ₗ[K] (koszulIdx p q r → K) where
  toFun v x := ∑ j : Fin p, if h : j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1 then (-1 : K) ^ (x.1.1.filter (· < j)).card * v (mkKIns x j h.1 h.2) else 0
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private def koszulAug (K : Type*) [Field K] (p q : ℕ) (hq : 0 < q) : (koszulIdx p q 0 → K) →ₗ[K] K where
  toFun v := v ⟨(∅, fun _ ↦ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩), by simp⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def subRPerm (p r : ℕ) (hp : 0 < p) : Equiv.Perm {S : Finset (Fin p) // S.card = r} where
  toFun S := ⟨S.1.map (cycPerm p hp).toEmbedding, by simp [S.2]⟩; invFun S := ⟨S.1.map (cycPerm p hp).symm.toEmbedding, by simp [S.2]⟩
  left_inv S := Subtype.ext (by ext x; simp); right_inv S := Subtype.ext (by ext x; simp)

private lemma subRPerm_pow (p r : ℕ) (hp : 0 < p) (k : ℕ) (S : {S : Finset (Fin p) // S.card = r}) :
    ((subRPerm p r hp ^ k) S).1 = S.1.map (cycPerm p hp ^ k).toEmbedding := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]; change ((subRPerm p r hp ^ k) S).1.map _ = _; rw [ih]; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ', Equiv.Perm.mul_apply]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ↦ ⟨y, hy, rfl⟩, fun ⟨y, hy, rfl⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩

private lemma subRPerm_free (p : ℕ) [Fact p.Prime] {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    let τ := subRPerm p r (Fact.out : p.Prime).pos
    (τ ^ p = 1) ∧ (∀ S (t : Fin p), 0 < t.1 → (τ ^ t.1) S ≠ S) := by
  have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos; let τ := subRPerm p r hp.pos
  have hτp : τ ^ p = 1 := Equiv.ext fun S ↦ Subtype.ext <| by rw [subRPerm_pow, cycPerm_pow_self]; ext x; simp
  refine ⟨hτp, fun S t ht hfix ↦ ?_⟩
  have hτ1 : τ S = S := perm_fix_of_pow_prime_fix p τ hτp ht t.2 hfix
  have hiter : ∀ k (a : Fin p), a ∈ S.1 → (σ ^ k) a ∈ S.1 := fun k a ha ↦ by
    have hk : (τ ^ k) S = S := by induction k with | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ1]
    have hm : (σ ^ k) a ∈ ((τ ^ k) S).1 := by rw [subRPerm_pow]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
    rwa [hk] at hm
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
  have huniv : S.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    rw [← (Fin.ext (by rw [cycPerm_pow, Nat.add_mod_mod, show a₀.1 + (x.1 + p - a₀.1) = x.1 + p by have := a₀.2; omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]) : (σ ^ ((x.1 + p - a₀.1) % p)) a₀ = x)]
    exact hiter _ a₀ ha₀
  have : r = p := by rw [← S.2, huniv]; simp; omega

private lemma koszulOp_orbit_conj (p : ℕ) [Fact p.Prime] {q r : ℕ} (hq2 : 2 ≤ q) (hr1 : 1 ≤ r) (hrp : r < p) :
    let hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos; let SubR := {S : Finset (Fin p) // S.card = r}
    let dimOf (S : SubR) (j : Fin p) : ℕ := if j ∈ S.1 then q - 1 else q
    let jOf (t : Fin p) : Fin p := (σ ^ t.1).symm ⟨0, hp.pos⟩
    let Aop (S₀ : SubR) (t : Fin p) : Module.End K ((∀ j : Fin p, Fin (dimOf S₀ j)) → K) :=
      (if jOf t ∈ S₀.1 then (-1 : K) ^ (r - 1) else 1) • depAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t)))
    ∃ (Orb : Type) (_ : Fintype Orb) (rep : Orb → SubR)
      (e : (koszulIdx p q r → K) ≃ₗ[K] (∀ o : Orb, Fin p → (∀ j : Fin p, Fin (dimOf (rep o) j)) → K)),
      ∀ v, e (koszulOp K p q r v) = LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop (rep o))) (e v) := by
  classical
  have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos; let SubR := {S : Finset (Fin p) // S.card = r}
  let τ := subRPerm p r hp.pos; obtain ⟨hτp, hfree⟩ := subRPerm_free p hr1 hrp
  have hτ_mod : ∀ n, τ ^ n = τ ^ (n % p) := fun n ↦ by conv_lhs => rw [← Nat.div_add_mod n p]; rw [pow_add, pow_mul, hτp, one_pow, one_mul]
  let rel : Setoid SubR :=
    ⟨fun S₁ S₂ ↦ ∃ k : Fin p, (τ ^ k.1) S₁ = S₂,
      ⟨fun _ ↦ ⟨⟨0, hp.pos⟩, by simp⟩, fun {S₁ S₂} ⟨k, hk⟩ ↦ ⟨⟨(p - k.1) % p, Nat.mod_lt _ hp.pos⟩, by
          rw [← hk, ← Equiv.Perm.mul_apply, ← pow_add, hτ_mod, show ((p - k.1) % p + k.1) % p = 0 by
            by_cases h0 : k.1 = 0 <;> [simp [h0]; (rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel k.2.le, Nat.mod_self])]]; rfl⟩,
       fun ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦ ⟨⟨(k₂.1 + k₁.1) % p, Nat.mod_lt _ hp.pos⟩, by rw [← h2, ← h1, ← Equiv.Perm.mul_apply, ← pow_add, hτ_mod]⟩⟩⟩
  let Orb := Quotient rel; letI : Fintype Orb := Quotient.fintype rel
  let dimOf (S : SubR) (j : Fin p) : ℕ := if j ∈ S.1 then q - 1 else q
  let jOf (t : Fin p) : Fin p := (σ ^ t.1).symm ⟨0, hp.pos⟩
  let Aop (S₀ : SubR) (t : Fin p) : Module.End K ((∀ j : Fin p, Fin (dimOf S₀ j)) → K) :=
    (if jOf t ∈ S₀.1 then (-1 : K) ^ (r - 1) else 1) • depAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t)))
  have huniq : ∀ S (t₁ t₂ : Fin p), (τ ^ t₁.1) S = (τ ^ t₂.1) S → t₁ = t₂ := fun S t₁ t₂ hEq ↦ by
    by_contra hne; let d : Fin p := ⟨(t₁.1 + p - t₂.1) % p, Nat.mod_lt _ hp.pos⟩
    have hd0 : 0 < d.1 := by
      dsimp only [d]; have : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h)
      by_cases hlt : t₂.1 < t₁.1
      · rw [show t₁.1 + p - t₂.1 = (t₁.1 - t₂.1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hfree S d hd0 <| (τ ^ t₁.1).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hEq, ← Equiv.Perm.mul_apply, ← pow_add, hτ_mod,
        show (d.1 + t₂.1) % p = t₁.1 by dsimp only [d]; rw [Nat.mod_add_mod, show t₁.1 + p - t₂.1 + t₂.1 = t₁.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t₁.2]]
  let sigmaToIdx (s : Σ o : Orb, Fin p × (∀ j : Fin p, Fin (dimOf o.out j))) : koszulIdx p q r :=
    ⟨(((τ ^ s.2.1.1) s.1.out).1, fun i ↦ ⟨(s.2.2 ((σ ^ s.2.1.1).symm i)).1, by have hlt := (s.2.2 ((σ ^ s.2.1.1).symm i)).2; dsimp only [dimOf] at hlt; split_ifs at hlt <;> omega⟩),
      ⟨((τ ^ s.2.1.1) s.1.out).2, fun i hi ↦ by
        rw [subRPerm_pow] at hi; obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hi
        simpa [dimOf, show (σ ^ s.2.1.1).symm i = a by rw [← hEq]; simp, ha] using (s.2.2 ((σ ^ s.2.1.1).symm i)).2⟩⟩
  have hbij : Function.Bijective sigmaToIdx := by
    refine ⟨fun ⟨o₁, t₁, β₁⟩ ⟨o₂, t₂, β₂⟩ hEq ↦ ?_, fun x ↦ ?_⟩
    · have hS : (τ ^ t₁.1) o₁.out = (τ ^ t₂.1) o₂.out := Subtype.ext (congrArg (fun z ↦ z.1.1) hEq)
      have ho : o₁ = o₂ := by rw [← (Quotient.sound ⟨t₁, rfl⟩).symm.trans (Quotient.out_eq o₁), hS, (Quotient.sound ⟨t₂, rfl⟩).symm.trans (Quotient.out_eq o₂)]
      subst ho; have ht := huniq o₁.out t₁ t₂ hS; subst ht
      refine Sigma.ext rfl (heq_of_eq <| Prod.ext rfl <| funext fun j ↦ Fin.ext ?_)
      simpa [sigmaToIdx] using congrArg Fin.val (congrFun (congrArg (fun z ↦ z.1.2) hEq) ((σ ^ t₁.1) j))
    · let S : SubR := ⟨x.1.1, x.2.1⟩; let o : Orb := Quotient.mk rel S
      obtain ⟨t, ht⟩ := Quotient.exact (Quotient.out_eq o : Quotient.mk rel o.out = Quotient.mk rel S)
      refine ⟨⟨o, t, fun j ↦ ⟨(x.1.2 ((σ ^ t.1) j)).1, by
        dsimp only [dimOf]; split_ifs with hj
        · exact x.2.2 _ (by rw [← congrArg Subtype.val ht, subRPerm_pow]; exact Finset.mem_map.mpr ⟨j, hj, rfl⟩)
        · exact (x.1.2 _).2⟩⟩, Subtype.ext <| Prod.ext (congrArg Subtype.val ht) <| funext fun _ ↦ Fin.ext <| by simp [sigmaToIdx]⟩
  let idxE := Equiv.ofBijective sigmaToIdx hbij
  let e : (koszulIdx p q r → K) ≃ₗ[K] (∀ o : Orb, Fin p → (∀ j : Fin p, Fin (dimOf o.out j)) → K) :=
    { toFun := fun v o t β ↦ v (idxE ⟨o, t, β⟩), invFun := fun w x ↦ let s := idxE.symm x; w s.1 s.2.1 s.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ by dsimp; rw [idxE.apply_symm_apply], right_inv := fun w ↦ funext fun o ↦ funext fun t ↦ funext fun β ↦ by dsimp; rw [idxE.symm_apply_apply] }
  refine ⟨Orb, inferInstance, Quotient.out, e, fun v ↦ funext fun o ↦ funext fun t ↦ funext fun β ↦ ?_⟩; let S₀ := o.out
  have hmem0 : (⟨0, hp.pos⟩ : Fin p) ∈ ((τ ^ t.1) S₀).1 ↔ jOf t ∈ S₀.1 := by
    rw [subRPerm_pow, Finset.mem_map]; exact ⟨fun ⟨a, ha, h⟩ ↦ by rwa [show jOf t = a by dsimp [jOf]; rw [← h]; simp], fun hj ↦ ⟨jOf t, hj, by simp [jOf]⟩⟩
  have hσ_prev : σ ^ (σ.symm t).1 * σ = σ ^ t.1 := by
    rw [← pow_succ, cycPerm_symm_val]; by_cases ht : t.1 = 0 <;> [rw [if_pos ht, ht, Nat.sub_add_cancel hp.pos, cycPerm_pow_self, pow_zero]; rw [if_neg ht, Nat.sub_add_cancel (by omega)]]
  have hτ_prev : ((τ ^ t.1) S₀).1.map σ.symm.toEmbedding = ((τ ^ (σ.symm t).1) S₀).1 := by
    rw [subRPerm_pow, subRPerm_pow]; ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, rfl⟩ ↦ ⟨b, hb, σ.injective (by rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hσ_prev])⟩,
      fun ⟨b, hb, rfl⟩ ↦ ⟨(σ ^ t.1) b, ⟨b, hb, rfl⟩, by rw [← hσ_prev, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]⟩⟩
  have hupd : ∀ (y : Fin (dimOf S₀ (jOf t))) (hy : (⟨0, hp.pos⟩ : Fin p) ∈ (sigmaToIdx ⟨o, t, β⟩).1.1 → y.1 < q - 1),
      mkKShift hp.pos (sigmaToIdx ⟨o, t, β⟩) ⟨y.1, by have := y.2; dsimp only [dimOf] at this; split_ifs at this <;> omega⟩ hy =
      sigmaToIdx ⟨o, σ.symm t, Function.update β (jOf t) y⟩ := fun y _ ↦ Subtype.ext <| Prod.ext hτ_prev <| funext fun i ↦ Fin.ext <| by
    have hs : (σ ^ (σ.symm t).1).symm i = (σ ^ t.1).symm (σ i) := by rw [← hσ_prev]; simp [Equiv.Perm.mul_def]
    by_cases h0 : σ i = ⟨0, hp.pos⟩
    · simp [sigmaToIdx, h0, hs, jOf]
    · simp [sigmaToIdx, h0, hs, show (σ ^ (σ.symm t).1).symm i ≠ jOf t from fun h ↦ h0 ((σ ^ t.1).symm.injective (hs ▸ h))]
  change koszulOp K p q r v (sigmaToIdx ⟨o, t, β⟩) = (if jOf t ∈ S₀.1 then (-1 : K) ^ (r - 1) else 1) *
    ∑ y : Fin (dimOf S₀ (jOf t)), jordanBlock K (dimOf S₀ (jOf t)) (Pi.single y 1) (β (jOf t)) * v (sigmaToIdx ⟨o, σ.symm t, Function.update β (jOf t) y⟩)
  dsimp only [koszulOp, LinearMap.coe_mk, AddHom.coe_mk]; simp only [hmem0]; congr 1
  by_cases hj : jOf t ∈ S₀.1
  · have hd : dimOf S₀ (jOf t) = q - 1 := by simp [dimOf, hj]
    simp only [hj, true_implies]; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : Fin q ↦ y.1 < q - 1))]
    · symm; refine Finset.sum_bij (fun (y : Fin (dimOf S₀ (jOf t))) _ ↦ (⟨y.1, by have := y.2; omega⟩ : Fin q))
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := y.2; omega⟩) (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun y hy ↦ ⟨⟨y.1, by rw [hd]; exact (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun y _ ↦ by
          have hylt : y.1 < q - 1 := by have := y.2; omega
          simp only [hylt, ↓reduceDIte]
          have hjb := (jordanBlock_fin_cast (K := K) hd y (β (jOf t))).trans (jordanBlock_sub_eq (K := K) hq2 (y.cast hd) ((β (jOf t)).cast hd)).symm
          rw [show (sigmaToIdx ⟨o, t, β⟩).1.2 ⟨0, hp.pos⟩ = ⟨((β (jOf t)).cast hd).1, by have := ((β (jOf t)).cast hd).2; omega⟩ from Fin.ext rfl, ← hjb]
          congr 1; exact (congrArg v (hupd y fun _ ↦ hylt)).symm
    · intro y _ hy; simp [show ¬ y.1 < q - 1 from fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
  · have hd : dimOf S₀ (jOf t) = q := by simp [dimOf, hj]
    simp only [hj, false_implies, ↓reduceDIte]; symm
    refine Finset.sum_bij (fun (y : Fin (dimOf S₀ (jOf t))) _ ↦ y.cast hd) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h)) (fun y _ ↦ ⟨y.cast hd.symm, Finset.mem_univ _, Fin.ext rfl⟩) fun y _ ↦ by
        rw [show (sigmaToIdx ⟨o, t, β⟩).1.2 ⟨0, hp.pos⟩ = (β (jOf t)).cast hd from Fin.ext rfl, jordanBlock_fin_cast (K := K) hd y (β (jOf t))]
        congr 1; exact (congrArg v (hupd y fun h ↦ absurd (hmem0.mp h) hj)).symm

private lemma koszulOp_free_of_lt (p : ℕ) [Fact p.Prime] [CharP K p] {i r : ℕ} (hi : 1 ≤ i) (hr1 : 1 ≤ r) (hrp : r < p) :
    ((koszulOp K p (p ^ i) r - 1) ^ (p * p ^ i) = 0) ∧ (∀ c, c ≠ p * p ^ i → blockCount (koszulOp K p (p ^ i) r) c = 0) := by
  classical
  have hp : p.Prime := Fact.out; let q := p ^ i; have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨Orb, _, rep, eOrb, heOrb⟩ := koszulOp_orbit_conj (K := K) p hq2 hr1 hrp
  let σ := cycPerm p hp.pos; let jOf (t : Fin p) : Fin p := (σ ^ t.1).symm ⟨0, hp.pos⟩
  let dimOf (S : {S : Finset (Fin p) // S.card = r}) (j : Fin p) : ℕ := if j ∈ S.1 then q - 1 else q
  let sgnOf (S : {S : Finset (Fin p) // S.card = r}) (t : Fin p) : K := if jOf t ∈ S.1 then (-1 : K) ^ (r - 1) else 1
  let Aop (S : {S : Finset (Fin p) // S.card = r}) (t : Fin p) : Module.End K ((∀ j : Fin p, Fin (dimOf S j)) → K) :=
    sgnOf S t • depAct (dimOf S) (jOf t) (jordanBlock K (dimOf S (jOf t)))
  have hjOf_val : ∀ t : Fin p, jOf t = ⟨(p - t.1) % p, Nat.mod_lt _ hp.pos⟩ := fun t ↦ (σ ^ t.1).injective <| by
    rw [Equiv.apply_symm_apply]; apply Fin.ext; rw [cycPerm_pow, Nat.mod_add_mod]
    by_cases ht0 : t.1 = 0 <;> [simp [ht0]; (rw [Nat.mod_eq_of_lt (by omega : p - t.1 < p), Nat.sub_add_cancel t.2.le, Nat.mod_self])]
  let jEquiv : Fin p ≃ Fin p :=
    ⟨jOf, fun j ↦ ⟨(p - j.1) % p, Nat.mod_lt _ hp.pos⟩,
      fun t ↦ Fin.ext <| by rw [hjOf_val]; by_cases h0 : t.1 = 0 <;> [simp [h0]; (rw [Nat.mod_eq_of_lt (by omega), Nat.sub_sub_self t.2.le, Nat.mod_eq_of_lt t.2])],
      fun j ↦ Fin.ext <| by rw [hjOf_val]; by_cases h0 : j.1 = 0 <;> [simp [h0]; (rw [Nat.mod_eq_of_lt (by omega), Nat.sub_sub_self j.2.le, Nat.mod_eq_of_lt j.2])]⟩
  have hpiece : ∀ o : Orb, ((twistedCyclicOp K p (Aop (rep o)) - 1) ^ (p * q) = 0) ∧ (∀ c, c ≠ p * q → blockCount (twistedCyclicOp K p (Aop (rep o))) c = 0) := fun o ↦ by
    let S := rep o; have hsgn_sq : ∀ t, sgnOf S t * (sgnOf S t)⁻¹ = 1 := fun t ↦ mul_inv_cancel₀ (by dsimp [sgnOf]; split_ifs <;> simp)
    let Ainv (t : Fin p) := (sgnOf S t)⁻¹ • depAct (K := K) (dimOf S) (jOf t) (jordanBlock K (dimOf S (jOf t)) ^ (q - 1))
    obtain ⟨eS, heS⟩ := twistedCyclicOp_conj_cyclicIndOp p (Aop S) Ainv
      (fun t ↦ by dsimp only [Aop, Ainv]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsgn_sq, one_smul, ← depAct_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q), jordanBlock_pow_prime_pow p (by dsimp [dimOf]; split_ifs <;> omega), depAct_one])
      (fun t ↦ by dsimp only [Aop, Ainv]; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm, hsgn_sq, one_smul, ← depAct_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), jordanBlock_pow_prime_pow p (by dsimp [dimOf]; split_ifs <;> omega), depAct_one])
    have hcommA : (Set.univ : Set (Fin p)).Pairwise (Function.onFun Commute (Aop S)) :=
      fun _ _ _ _ hne ↦ ((depAct_comm (dimOf S) (jEquiv.injective.ne hne) _ _).smul_left _).smul_right _
    let F := Finset.univ.noncommProd (fun j : Fin p ↦ depAct (K := K) (dimOf S) j (jordanBlock K (dimOf S j))) (depAct_pairwise (dimOf S) _ _)
    have hsign_prod : ∏ t : Fin p, sgnOf S t = 1 := by
      have hfil : (Finset.univ.filter fun t : Fin p ↦ jOf t ∈ S.1).card = r := by
        rw [← S.2]; exact Finset.card_bij (fun t _ ↦ jOf t) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
          (fun _ _ _ _ h ↦ jEquiv.injective h) (fun j hj ↦ ⟨jEquiv.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [jEquiv] using hj⟩, jEquiv.apply_symm_apply j⟩)
      rw [show ∏ t : Fin p, sgnOf S t = ((-1 : K) ^ (r - 1)) ^ r by rw [← hfil, ← Finset.prod_const]; simp only [sgnOf, Finset.prod_ite, Finset.prod_const_one, mul_one], ← pow_mul]
      rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show (r - 1) * r = 2 * ((r - 1) * k) by omega, pow_mul, neg_one_sq, one_pow]
      · rw [show (r - 1) * r = 2 * (k * r) by omega, pow_mul, neg_one_sq, one_pow]
    have hH_eq : Aop S ⟨0, hp.pos⟩ * prefixProd (Aop S) (p - 1) (Nat.sub_lt hp.pos Nat.one_pos) = F := by
      rw [mul_prefixProd_eq_univ_noncommProd hp.pos (Aop S) hcommA]
      have hsmul : ∀ T : Finset (Fin p), T.noncommProd (Aop S) (fun _ _ _ _ hne ↦ hcommA (Set.mem_univ _) (Set.mem_univ _) hne) =
          (∏ t ∈ T, sgnOf S t) • T.noncommProd (fun t ↦ depAct (dimOf S) (jOf t) (jordanBlock K (dimOf S (jOf t))))
            (fun _ _ _ _ hne ↦ depAct_comm (dimOf S) (jEquiv.injective.ne hne) _ _) := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; rfl
      rw [hsmul, hsign_prod, one_smul]
      have hmap : (Finset.univ : Finset (Fin p)) = Finset.univ.map jEquiv.toEmbedding := by
        ext j; simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]; exact ⟨jEquiv.symm j, jEquiv.apply_symm_apply j⟩
      dsimp only [F]; conv_rhs => rw [Finset.noncommProd_congr hmap (fun _ _ ↦ rfl)]
      exact (noncommProd_map_eq Finset.univ jEquiv.toEmbedding _ _).symm
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin p, j₀ ∉ S.1 := by by_contra hall; push Not at hall; have : r = p := by rw [← S.2, Finset.eq_univ_iff_forall.mpr hall]; simp; omega
    obtain ⟨hF0, hFfree⟩ := blockCount_depAct_prod_free (K := K) p (dimOf S) j₀ i (by simp [dimOf, hj₀, q]) (fun j ↦ by dsimp [dimOf]; split_ifs <;> omega)
    refine ⟨LinearMap.ext fun w ↦ eS.injective <| by
      rw [pow_sub_one_conj eS heS, hH_eq, map_zero]; funext t; rw [cyclicIndOp_sub_one_pow_mul p, hF0, LinearMap.zero_apply]; rfl, fun c hc ↦ ?_⟩
    rw [blockCount_conj _ _ eS heS c, hH_eq]; have hbc := blockCount_cyclicIndOp p (f := F) ⟨q, hF0⟩
    by_cases hdvd : p ∣ c
    · obtain ⟨d, rfl⟩ := hdvd; rcases Nat.eq_zero_or_pos d with rfl | hd0; · simp; · rw [hbc.2 d hd0]; exact hFfree d fun h ↦ hc (by rw [h])
    · exact hbc.1 c hdvd
  refine ⟨LinearMap.ext fun v ↦ eOrb.injective ?_, fun c hc ↦ ?_⟩
  · rw [pow_sub_one_conj eOrb heOrb, map_zero]; funext o
    have hpi : ∀ k (w : ∀ o : Orb, _), ((LinearMap.piMap (fun o ↦ twistedCyclicOp K p (Aop (rep o))) - 1) ^ k) w o = ((twistedCyclicOp K p (Aop (rep o)) - 1) ^ k) (w o) := fun k ↦ by
      induction k with | zero => intro _; simp | succ k ih => intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
    rw [hpi, (hpiece o).1, LinearMap.zero_apply]; rfl
  · rw [blockCount_conj _ _ eOrb heOrb c, blockCount_piMap]; exact Finset.sum_eq_zero fun o _ ↦ (hpiece o).2 c hc

private lemma pos_shift_card {p : ℕ} (hp : 0 < p) (T : Finset (Fin p)) {j : Fin p} (hj0 : j ≠ ⟨0, hp⟩) :
    (T.filter (· < j)).card = ((T.map (cycPerm p hp).symm.toEmbedding).filter (· < (cycPerm p hp).symm j)).card + if (⟨0, hp⟩ : Fin p) ∈ T then 1 else 0 := by
  let σ := cycPerm p hp; have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
  have hσj : (σ.symm j).1 = j.1 - 1 := by rw [cycPerm_symm_val, if_neg hj_pos.ne']
  have hbij : ((T.erase ⟨0, hp⟩).filter (· < j)).card = ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card :=
    Finset.card_bij (fun a _ ↦ σ.symm a)
      (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_erase] at ha; rw [Finset.mem_filter, Finset.mem_map]; refine ⟨⟨a, ha.1.2, rfl⟩, ?_⟩
                     change (σ.symm a).1 < (σ.symm j).1; rw [cycPerm_symm_val, if_neg (fun h ↦ ha.1.1 (Fin.ext h)), hσj]; have : a.1 < j.1 := ha.2; omega)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hb; obtain ⟨⟨a, ha, rfl⟩, hlt⟩ := hb
                     have ha0 : a ≠ ⟨0, hp⟩ := fun h ↦ by subst h; change (σ.symm ⟨0, hp⟩).1 < (σ.symm j).1 at hlt; rw [cycPerm_symm_val, if_pos rfl, hσj] at hlt; omega
                     refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, ha⟩, ?_⟩, rfl⟩
                     change (σ.symm a).1 < (σ.symm j).1 at hlt; rw [cycPerm_symm_val, if_neg (fun h ↦ ha0 (Fin.ext h)), hσj] at hlt; change a.1 < j.1; omega)
  by_cases h0T : (⟨0, hp⟩ : Fin p) ∈ T
  · simp only [h0T, ↓reduceIte]
    have hfil : T.filter (· < j) = insert ⟨0, hp⟩ ((T.erase ⟨0, hp⟩).filter (· < j)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨haT, haj⟩ ↦ if h : a = ⟨0, hp⟩ then Or.inl h else Or.inr ⟨⟨h, haT⟩, haj⟩, fun h ↦ h.elim (fun h ↦ h ▸ ⟨h0T, hj_pos⟩) fun ⟨⟨_, haT⟩, haj⟩ ↦ ⟨haT, haj⟩⟩
    rw [hfil, Finset.card_insert_of_notMem (by simp), hbij]
  · simp only [h0T, ↓reduceIte, add_zero]; rwa [Finset.erase_eq_of_notMem h0T] at hbij

private lemma koszulDiff_comm (p : ℕ) [Fact p.Prime] {q : ℕ} (hq2 : 2 ≤ q) (r : ℕ) (v : koszulIdx p q (r + 1) → K) :
    koszulDiff K p q r (koszulOp K p q (r + 1) v) = koszulOp K p q r (koszulDiff K p q r v) := by
  have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos; funext x; obtain ⟨⟨T, α⟩, hT_card, hT_lt⟩ := x
  have hmem_map : ∀ (S : Finset (Fin p)) (a : Fin p), a ∈ S.map σ.symm.toEmbedding ↔ σ a ∈ S := fun S a ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]; exact ⟨fun ⟨b, hb, h⟩ ↦ by rw [← h, Equiv.apply_symm_apply]; exact hb, fun h ↦ ⟨σ a, h, Equiv.symm_apply_apply σ a⟩⟩
  have hmap_ins : ∀ j (S : Finset (Fin p)), (insert j S).map σ.symm.toEmbedding = insert (σ.symm j) (S.map σ.symm.toEmbedding) := fun j S ↦ by ext a; simp
  have hv_mul : ∀ (c₁ c₂ : K) {S₁ S₂ : Finset (Fin p)} {β : Fin p → Fin q} {h₁ h₂}, c₁ = c₂ → S₁ = S₂ → c₁ * v ⟨(S₁, β), h₁⟩ = c₂ * v ⟨(S₂, β), h₂⟩ := by rintro c₁ _ S₁ _ β h₁ h₂ rfl rfl; rfl
  let x0 : koszulIdx p q r := ⟨(T, α), hT_card, hT_lt⟩
  dsimp only [koszulDiff, koszulOp, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.mul_sum]
  have hrhs_swap :
      (∑ y : Fin q, (if (⟨0, hp.pos⟩ : Fin p) ∈ T then (-1 : K) ^ (r - 1) else 1) * (jordanBlock K q (Pi.single y 1) (α ⟨0, hp.pos⟩) *
          if hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1 then ∑ k : Fin p, if hk : k ∉ (mkKShift hp.pos x0 y hy).1.1 ∧ ((mkKShift hp.pos x0 y hy).1.2 k).1 < q - 1 then
            (-1 : K) ^ ((mkKShift hp.pos x0 y hy).1.1.filter (· < k)).card * v (mkKIns (mkKShift hp.pos x0 y hy) k hk.1 hk.2) else 0 else 0)) =
      ∑ j : Fin p, ∑ y : Fin q, (if (⟨0, hp.pos⟩ : Fin p) ∈ T then (-1 : K) ^ (r - 1) else 1) * (jordanBlock K q (Pi.single y 1) (α ⟨0, hp.pos⟩) *
          if hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1 then if hk : σ.symm j ∉ (mkKShift hp.pos x0 y hy).1.1 ∧ ((mkKShift hp.pos x0 y hy).1.2 (σ.symm j)).1 < q - 1 then
            (-1 : K) ^ ((mkKShift hp.pos x0 y hy).1.1.filter (· < σ.symm j)).card * v (mkKIns (mkKShift hp.pos x0 y hy) (σ.symm j) hk.1 hk.2) else 0 else 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1
    · simp only [eq_true hy, ↓reduceDIte, Finset.mul_sum]; exact (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).symm
    · simp only [eq_false hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  rw [hrhs_swap]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj0 : j = ⟨0, hp.pos⟩
  · subst hj0
    have h0_fil : (T.filter (· < ⟨0, hp.pos⟩)).card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ not_lt_of_ge (Nat.zero_le a.1))
    by_cases h0T : (⟨0, hp.pos⟩ : Fin p) ∈ T
    · have hnotR : σ.symm ⟨0, hp.pos⟩ ∈ T.map σ.symm.toEmbedding := by rw [hmem_map, Equiv.apply_symm_apply]; exact h0T
      simp only [show ¬ ((⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1) from fun h ↦ h.1 h0T, ↓reduceDIte]
      symm; exact Finset.sum_eq_zero fun y _ ↦ by dsimp only [mkKShift, x0]; split_ifs with hy hk <;> first | exact absurd hnotR hk.1 | ring
    · have hnotR : σ.symm ⟨0, hp.pos⟩ ∉ T.map σ.symm.toEmbedding := by rw [hmem_map, Equiv.apply_symm_apply]; exact h0T
      have hpos_last : ((T.map σ.symm.toEmbedding).filter (· < σ.symm ⟨0, hp.pos⟩)).card = r := by
        rw [show (T.map σ.symm.toEmbedding).filter (· < σ.symm ⟨0, hp.pos⟩) = T.map σ.symm.toEmbedding by
          ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha; change a.1 < (σ.symm ⟨0, hp.pos⟩).1; rw [cycPerm_symm_val, if_pos rfl]
          have : a.1 ≠ p - 1 := fun h ↦ hnotR ((Fin.ext (by rw [cycPerm_symm_val, if_pos rfl]; exact h) : a = σ.symm ⟨0, hp.pos⟩) ▸ ha); omega]; simp [hT_card]
      by_cases hα0 : (α ⟨0, hp.pos⟩).1 < q - 1
      · simp only [eq_true (⟨h0T, hα0⟩ : (⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1), mkKIns, mkKShift, x0, h0_fil, pow_zero, one_mul, Finset.mem_insert_self, ↓reduceIte, Nat.add_sub_cancel, h0T, hpos_last, Function.comp_apply, Equiv.apply_symm_apply, Function.update_self, Finset.mul_sum, true_implies, false_implies, ↓reduceDIte]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hylt : y.1 < q - 1
        · simp only [hylt, hnotR, not_false_eq_true, and_self, ↓reduceDIte, ← mul_assoc]; exact hv_mul _ _ (by ring) (hmap_ins ⟨0, hp.pos⟩ T)
        · simp only [hylt, and_false, ↓reduceDIte, mul_zero]
      · simp only [show ¬ ((⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1) from fun h ↦ hα0 h.2, mkKShift, x0, h0T, ↓reduceIte, one_mul, false_implies, ↓reduceDIte, Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
        symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hylt : y.1 < q - 1
        · rw [jordanBlock_top_zero hq2 y (α ⟨0, hp.pos⟩) hylt (by omega), zero_mul]
        · simp only [show ¬ (σ.symm ⟨0, hp.pos⟩ ∉ T.map σ.symm.toEmbedding ∧ y.1 < q - 1) from fun h ↦ hylt h.2, ↓reduceDIte, mul_zero]
  · have h0_ins : (⟨0, hp.pos⟩ : Fin p) ∈ insert j T ↔ (⟨0, hp.pos⟩ : Fin p) ∈ T := by simp [Finset.mem_insert, Ne.symm hj0]
    have hmem_j : σ.symm j ∉ T.map σ.symm.toEmbedding ↔ j ∉ T := by rw [hmem_map, Equiv.apply_symm_apply]
    by_cases hcond : j ∉ T ∧ (α j).1 < q - 1
    · simp only [eq_true hcond, ↓reduceDIte, mkKIns, mkKShift, x0, h0_ins, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1
      · have hkR : σ.symm j ∉ T.map σ.symm.toEmbedding ∧ ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) (σ.symm j)).1 < q - 1 := by
          rw [hmem_j, Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj0]; exact hcond
        simp only [eq_true hy, eq_true hkR, ↓reduceDIte]; rw [pos_shift_card hp.pos T hj0]
        by_cases h0T : (⟨0, hp.pos⟩ : Fin p) ∈ T
        · have hr1 : 1 ≤ r := by rw [← hT_card]; exact Finset.card_pos.mpr ⟨⟨0, hp.pos⟩, h0T⟩
          simp only [h0T, ↓reduceIte, Nat.add_sub_cancel, ← mul_assoc]
          have hsign : (-1 : K) ^ (((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card + 1) * (-1 : K) ^ r = (-1 : K) ^ (r - 1) * (-1 : K) ^ ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card := by
            rw [← pow_add, ← pow_add, show _ + 1 + r = (r - 1) + _ + 2 by omega, pow_add, neg_one_sq, mul_one]
          exact hv_mul _ _ (by rw [hsign]; ring) (hmap_ins j T)
        · simp only [h0T, ↓reduceIte, add_zero, ← mul_assoc]; exact hv_mul _ _ (by ring) (hmap_ins j T)
      · simp only [eq_false hy, ↓reduceDIte]; ring
    · simp only [eq_false hcond, ↓reduceDIte, mkKShift, x0]; symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hnotR : ¬ (σ.symm j ∉ T.map σ.symm.toEmbedding ∧ ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) (σ.symm j)).1 < q - 1) := by
        rw [hmem_j, Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj0]; exact hcond
      simp only [eq_false hnotR, ↓reduceDIte]; split_ifs <;> ring

private lemma koszulAug_comm (p : ℕ) [Fact p.Prime] {q : ℕ} (hq2 : 2 ≤ q) (v : koszulIdx p q 0 → K) :
    koszulAug K p q (by omega) (koszulOp K p q 0 v) = koszulAug K p q (by omega) v := by
  have hp : p.Prime := Fact.out; let top : Fin q := ⟨q - 1, by omega⟩
  dsimp only [koszulAug, koszulOp, mkKShift, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.notMem_empty, ↓reduceIte, one_mul, IsEmpty.forall_iff, ↓reduceDIte]
  rw [Finset.sum_eq_single top (fun y _ hy ↦ by rw [jordanBlock_top_zero hq2 y top (by have := y.2; have : y.1 ≠ q - 1 := fun h ↦ hy (Fin.ext h); omega) rfl, zero_mul]) (fun h ↦ absurd (Finset.mem_univ top) h),
    show jordanBlock K q (Pi.single top 1) top = 1 by simp [jordanBlock, shift_apply_val, top, show ¬ (q - 1 + 1 < q) by omega], one_mul]
  congr 1; exact Subtype.ext (Prod.ext (by simp) (funext fun j ↦ by simp only [Function.comp_apply]; by_cases h : cycPerm p hp.pos j = ⟨0, hp.pos⟩ <;> simp [h]))

private lemma koszul_exact_zero (p : ℕ) [Fact p.Prime] {q : ℕ} (hq2 : 2 ≤ q) :
    LinearMap.range (koszulDiff K p q 0) = LinearMap.ker (koszulAug K p q (by omega)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; dsimp only [koszulAug, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [show ¬ (q - 1 < q - 1) by omega]
  · intro v hv; rw [LinearMap.mem_ker] at hv; let Tset (α : Fin p → Fin q) : Finset (Fin p) := Finset.univ.filter fun j ↦ (α j).1 < q - 1
    refine ⟨fun y ↦ if hne : (Tset y.1.2).Nonempty then if (Tset y.1.2).min' hne ∈ y.1.1 then v ⟨(∅, y.1.2), by simp⟩ else 0 else 0, funext fun x ↦ ?_⟩
    have hxS : x.1.1 = ∅ := Finset.card_eq_zero.mp x.2.1; dsimp only [koszulDiff, mkKIns, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hne : (Tset x.1.2).Nonempty
    · let j₀ := (Tset x.1.2).min' hne; have hj₀ : (x.1.2 j₀).1 < q - 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      rw [Finset.sum_eq_single j₀ (fun j _ hne_j ↦ by split_ifs <;> simp_all [hne, hxS, Ne.symm hne_j]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp only [hxS, Finset.notMem_empty, hj₀, and_self, ↓reduceDIte, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul, hne, Finset.mem_singleton, ↓reduceIte]
      congr 1; exact Subtype.ext (Prod.ext hxS.symm rfl)
    · have hall : ∀ j : Fin p, x.1.2 j = ⟨q - 1, by omega⟩ := fun j ↦ Fin.ext <| by have : ¬ (x.1.2 j).1 < q - 1 := fun hlt ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩; have := (x.1.2 j).2; omega
      rw [show v x = 0 by rw [show x = ⟨(∅, fun _ ↦ ⟨q - 1, by omega⟩), by simp⟩ from Subtype.ext (Prod.ext hxS (funext hall))]; exact hv]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ (j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1) from fun h ↦ by rw [hall j] at h; exact lt_irrefl _ h.2]

private lemma card_filter_lt_insert {p : ℕ} (S : Finset (Fin p)) (a b : Fin p) :
    (a < b → a ∉ S → ((insert a S).filter (· < b)).card = (S.filter (· < b)).card + 1) ∧
    (b < a → ((insert a S).filter (· < b)).card = (S.filter (· < b)).card) :=
  ⟨fun hab ha ↦ by
    rw [show (insert a S).filter (· < b) = insert a (S.filter (· < b)) by
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]; exact ⟨fun ⟨h, hcb⟩ ↦ h.elim Or.inl fun hc ↦ Or.inr ⟨hc, hcb⟩, fun h ↦ h.elim (fun hc ↦ ⟨Or.inl hc, hc ▸ hab⟩) fun ⟨hc, hcb⟩ ↦ ⟨Or.inr hc, hcb⟩⟩,
      Finset.card_insert_of_notMem (by simp [ha])],
   fun hba ↦ congrArg Finset.card <| by
    ext c; simp only [Finset.mem_filter, Finset.mem_insert]; exact ⟨fun ⟨h, hcb⟩ ↦ h.elim (fun hc ↦ absurd (lt_trans hba (hc ▸ hcb)) (lt_irrefl b)) fun hc ↦ ⟨hc, hcb⟩, fun ⟨hc, hcb⟩ ↦ ⟨Or.inr hc, hcb⟩⟩⟩

private lemma koszulDiff_sq (p : ℕ) [Fact p.Prime] {q : ℕ} (r : ℕ) (v : koszulIdx p q (r + 2) → K) :
    koszulDiff K p q r (koszulDiff K p q (r + 1) v) = 0 := by
  funext x; dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let term (j₁ j₂ : Fin p) : K := if h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 then
    if h2 : j₂ ∉ (mkKIns x j₁ h1.1 h1.2).1.1 ∧ (x.1.2 j₂).1 < q - 1 then
      (-1 : K) ^ (x.1.1.filter (· < j₁)).card * ((-1 : K) ^ ((insert j₁ x.1.1).filter (· < j₂)).card * v (mkKIns (mkKIns x j₁ h1.1 h1.2) j₂ h2.1 h2.2)) else 0 else 0
  have hlhs : (∑ j₁ : Fin p, if h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 then
      (-1 : K) ^ (x.1.1.filter (· < j₁)).card * ∑ j₂ : Fin p, if h2 : j₂ ∉ (mkKIns x j₁ h1.1 h1.2).1.1 ∧ ((mkKIns x j₁ h1.1 h1.2).1.2 j₂).1 < q - 1 then
        (-1 : K) ^ ((mkKIns x j₁ h1.1 h1.2).1.1.filter (· < j₂)).card * v (mkKIns (mkKIns x j₁ h1.1 h1.2) j₂ h2.1 h2.2) else 0 else 0) =
      ∑ j₁ : Fin p, ∑ j₂ : Fin p, term j₁ j₂ := Finset.sum_congr rfl fun j₁ _ ↦ by
    by_cases h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1
    · simp only [eq_true h1, ↓reduceDIte, Finset.mul_sum, term, mkKIns]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp only [eq_false h1, ↓reduceDIte, term, Finset.sum_const_zero]
  rw [hlhs]
  have hanti : ∀ j₁ j₂ : Fin p, term j₁ j₂ + term j₂ j₁ = 0 := fun j₁ j₂ ↦ by
    by_cases heq : j₁ = j₂; · subst heq; simp [term, mkKIns]
    · by_cases h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1
      · by_cases h2 : j₂ ∉ x.1.1 ∧ (x.1.2 j₂).1 < q - 1
        · have h12 : j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1 := ⟨by simp [Ne.symm heq, h2.1], h2.2⟩
          have h21 : j₁ ∉ insert j₂ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 := ⟨by simp [heq, h1.1], h1.2⟩
          simp only [term, mkKIns, eq_true h1, eq_true h2, eq_true h12, eq_true h21, ↓reduceDIte, ← mul_assoc]
          have hv_add : ∀ (c₁ c₂ : K) {S₁ S₂ : Finset (Fin p)} {β : Fin p → Fin q} {h₁ h₂}, c₁ + c₂ = 0 → S₁ = S₂ → c₁ * v ⟨(S₁, β), h₁⟩ + c₂ * v ⟨(S₂, β), h₂⟩ = 0 := by rintro c₁ c₂ S₁ _ β h₁ h₂ hc rfl; rw [← add_mul, hc, zero_mul]
          refine hv_add _ _ ?_ (Finset.insert_comm j₂ j₁ x.1.1)
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · rw [(card_filter_lt_insert x.1.1 j₁ j₂).1 hlt h1.1, (card_filter_lt_insert x.1.1 j₂ j₁).2 hlt, pow_succ]; ring
          · rw [(card_filter_lt_insert x.1.1 j₁ j₂).2 hgt, (card_filter_lt_insert x.1.1 j₂ j₁).1 hgt h2.1, pow_succ]; ring
        · simp only [term, mkKIns, eq_true h1, eq_false h2, show ¬ (j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1) from fun h ↦ h2 ⟨fun hm ↦ h.1 (Finset.mem_insert_of_mem hm), h.2⟩, ↓reduceDIte, add_zero]
      · simp only [term, mkKIns, eq_false h1, show ¬ (j₁ ∉ insert j₂ x.1.1 ∧ (x.1.2 j₁).1 < q - 1) from fun h ↦ h1 ⟨fun hm ↦ h.1 (Finset.mem_insert_of_mem hm), h.2⟩, ↓reduceDIte, zero_add]; split_ifs <;> rfl
  have hdecomp : ∀ j₁ : Fin p, (∑ j₂ : Fin p, term j₁ j₂) = (∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₁ j₂) + (∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) := fun j₁ ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1.le h2),
      show Finset.univ.filter (j₁ < ·) ∪ Finset.univ.filter (· < j₁) = Finset.univ.erase j₁ by ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), show term j₁ j₁ = 0 by simp [term, mkKIns], zero_add]
  simp_rw [hdecomp, Finset.sum_add_distrib]
  rw [show (∑ j₁ : Fin p, ∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) = ∑ j₁ : Fin p, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₂ j₁ by simp_rw [Finset.sum_filter]; rw [Finset.sum_comm], ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j₁ _ ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j₂ _ ↦ hanti j₁ j₂

private lemma koszul_exact_succ (p : ℕ) [Fact p.Prime] {q : ℕ} (r : ℕ) :
    LinearMap.range (koszulDiff K p q (r + 1)) = LinearMap.ker (koszulDiff K p q r) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact LinearMap.mem_ker.mpr (koszulDiff_sq p r v)
  · intro v hv; rw [LinearMap.mem_ker] at hv; let Tset (α : Fin p → Fin q) : Finset (Fin p) := Finset.univ.filter fun j ↦ (α j).1 < q - 1
    let w : koszulIdx p q (r + 2) → K := fun y ↦ if hne : (Tset y.1.2).Nonempty then if hj₀ : (Tset y.1.2).min' hne ∈ y.1.1 then
      v ⟨(y.1.1.erase ((Tset y.1.2).min' hne), y.1.2), ⟨by rw [Finset.card_erase_of_mem hj₀, y.2.1]; rfl, fun i hi ↦ y.2.2 i (Finset.mem_of_mem_erase hi)⟩⟩ else 0 else 0
    refine ⟨w, funext fun x ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [x.2.1]; omega : 0 < x.1.1.card)
    have hT_ne : (Tset x.1.2).Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, x.2.2 a₀ ha₀⟩⟩
    let j₀ := (Tset x.1.2).min' hT_ne; have hj₀_lt : (x.1.2 j₀).1 < q - 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hT_ne)).2
    have hj₀_min : ∀ j : Fin p, (x.1.2 j).1 < q - 1 → j₀ ≤ j := fun j hj ↦ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hfil_j0 : ∀ S : Finset (Fin p), (∀ i ∈ S, (x.1.2 i).1 < q - 1) → (S.filter (· < j₀)).card = 0 :=
      fun S hS ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i hi ↦ not_lt.mpr (hj₀_min i (hS i hi)))
    dsimp only [koszulDiff, mkKIns, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj₀S : j₀ ∈ x.1.1
    · let x' : koszulIdx p q r := ⟨(x.1.1.erase j₀, x.1.2), ⟨by rw [Finset.card_erase_of_mem hj₀S, x.2.1]; rfl, fun i hi ↦ x.2.2 i (Finset.mem_of_mem_erase hi)⟩⟩
      have hv0 := congrFun hv x'; dsimp only [koszulDiff, mkKIns, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hv0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hv0
      simp only [eq_true (⟨by simp [x'], hj₀_lt⟩ : j₀ ∉ x'.1.1 ∧ (x'.1.2 j₀).1 < q - 1), ↓reduceDIte, hfil_j0 x'.1.1 x'.2.2, pow_zero, one_mul] at hv0
      have hv_x : ∀ h, v ⟨(insert j₀ x'.1.1, x'.1.2), h⟩ = v x := fun _ ↦ congrArg v (Subtype.ext (Prod.ext (Finset.insert_erase hj₀S) rfl))
      rw [hv_x] at hv0; rw [eq_neg_of_add_eq_zero_left hv0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.sum_neg_distrib,
        dif_neg (show ¬ (j₀ ∉ x.1.1 ∧ (x.1.2 j₀).1 < q - 1) from fun h ↦ h.1 hj₀S), zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hiff : (j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1) ↔ (j ∉ x'.1.1 ∧ (x'.1.2 j).1 < q - 1) := by simp [x', Finset.mem_erase, hj_ne]
      by_cases hcond : j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1
      · have hlt : j₀ < j := lt_of_le_of_ne (hj₀_min j hcond.2) hj_ne.symm
        simp only [eq_true hcond, eq_true (hiff.mp hcond), ↓reduceDIte]; dsimp only [w]; simp only [hT_ne, ↓reduceDIte, Finset.mem_insert_of_mem hj₀S]
        have hpos_eq : (x.1.1.filter (· < j)).card = (x'.1.1.filter (· < j)).card + 1 := by have h1 := (card_filter_lt_insert x'.1.1 j₀ j).1 hlt (by simp [x']); rwa [Finset.insert_erase hj₀S] at h1
        have hv_eq : ∀ {h₁ h₂}, v ⟨((insert j x.1.1).erase j₀, x.1.2), h₁⟩ = v ⟨(insert j x'.1.1, x'.1.2), h₂⟩ := fun {_ _} ↦ congrArg v (Subtype.ext (Prod.ext (Finset.erase_insert_of_ne hj_ne) rfl))
        rw [hpos_eq, pow_succ, hv_eq]; ring
      · simp only [eq_false hcond, eq_false (mt hiff.mpr hcond), ↓reduceDIte, neg_zero]
    · rw [Finset.sum_eq_single j₀]
      · simp only [eq_true (⟨hj₀S, hj₀_lt⟩ : j₀ ∉ x.1.1 ∧ (x.1.2 j₀).1 < q - 1), ↓reduceDIte, hfil_j0 x.1.1 x.2.2, pow_zero, one_mul]
        dsimp only [w]; simp only [hT_ne, ↓reduceDIte, Finset.mem_insert_self]; congr 1; exact Subtype.ext (Prod.ext (Finset.erase_insert hj₀S) rfl)
      · intro j _ hj; split_ifs with hcond
        · dsimp only [w]; simp only [hT_ne, ↓reduceDIte, show (Tset x.1.2).min' hT_ne ∉ insert j x.1.1 by change j₀ ∉ insert j x.1.1; simp [Ne.symm hj, hj₀S], mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma koszulDiff_top_injective (p : ℕ) [Fact p.Prime] {q : ℕ} : Function.Injective (koszulDiff K p q (p - 1)) := by
  have hp : p.Prime := Fact.out; intro v₁ v₂ hEq; funext x
  have hx_univ : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by rw [x.2.1, Nat.sub_add_cancel hp.one_le, Fintype.card_fin])
  let x0 : koszulIdx p q (p - 1) := ⟨(Finset.univ.erase ⟨0, hp.pos⟩, x.1.2),
    ⟨by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin], fun i _ ↦ x.2.2 i (hx_univ.symm ▸ Finset.mem_univ i)⟩⟩
  have heval : ∀ v : koszulIdx p q (p - 1 + 1) → K, koszulDiff K p q (p - 1) v x0 = v x := fun v ↦ by
    dsimp only [koszulDiff, mkKIns, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨0, hp.pos⟩ (fun j _ hj ↦ by simp [show ¬ (j ∉ x0.1.1 ∧ (x0.1.2 j).1 < q - 1) from fun h ↦ h.1 (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hfil0 : (x0.1.1.filter (· < ⟨0, hp.pos⟩)).card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ not_lt_of_ge (Nat.zero_le a.1))
    simp only [eq_true (⟨by simp [x0], x.2.2 ⟨0, hp.pos⟩ (hx_univ.symm ▸ Finset.mem_univ _)⟩ : (⟨0, hp.pos⟩ : Fin p) ∉ x0.1.1 ∧ (x0.1.2 ⟨0, hp.pos⟩).1 < q - 1), ↓reduceDIte, hfil0, pow_zero, one_mul]
    congr 1; exact Subtype.ext (Prod.ext (by simp [x0, hx_univ]) rfl)
  rw [← heval v₁, ← heval v₂, hEq]

end PrivateHelpers

public section

variable {K : Type*} [Field K]

/-! ### 1. Cyclic tuple shift, dependent coordinate actions, and `tenOp` -/

@[expose] def cycShiftTuple (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (I : Type*) : Module.End K ((Fin p → I) → K) where
  toFun v α := v (α ∘ cycPerm p (Fact.out : p.Prime).pos); map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem cycShiftTuple_apply (p : ℕ) [Fact p.Prime] (I : Type*) (v : (Fin p → I) → K) (α : Fin p → I) :
    cycShiftTuple K p I v α = v (α ∘ cycPerm p (Fact.out : p.Prime).pos) := rfl
theorem cycShiftTuple_pow (p : ℕ) [Fact p.Prime] (I : Type*) (k : ℕ) (v : (Fin p → I) → K) (α : Fin p → I) :
    (cycShiftTuple K p I ^ k) v α = v (α ∘ ⇑(cycPerm p (Fact.out : p.Prime).pos ^ k)) := by
  induction k generalizing v α with | zero => simp; rfl | succ k ih => rw [pow_succ', Module.End.mul_apply, cycShiftTuple_apply, ih, pow_succ', Equiv.Perm.coe_mul]; rfl
theorem cycShiftTuple_pow_p (p : ℕ) [Fact p.Prime] (I : Type*) : cycShiftTuple K p I ^ p = 1 :=
  LinearMap.ext fun v ↦ funext fun α ↦ by rw [cycShiftTuple_pow, cycPerm_pow_self]; rfl
theorem cycShiftTuple_comm_coordAct (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (j : Fin p) (f : Module.End K (I → K)) :
    cycShiftTuple K p I * coordAct j f = coordAct (cycPerm p (Fact.out : p.Prime).pos j) f * cycShiftTuple K p I := by
  let σ := cycPerm p (Fact.out : p.Prime).pos; refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  simp only [Module.End.mul_apply, cycShiftTuple_apply, coordAct_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (congrArg v (funext fun l ↦ ?_))
  by_cases hl : l = j; · subst hl; simp [σ]; · simp [Function.update_of_ne hl, Function.update_of_ne (σ.injective.ne hl), σ]
theorem coordAct_pairwise {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (h : Module.End K (I → K)) (S : Finset (Fin p)) :
    (S : Set (Fin p)).Pairwise (Function.onFun Commute fun j ↦ coordAct j h) := fun _ _ _ _ hne ↦ coordAct_comm hne h h

@[expose] def dCoordAct {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f : Module.End K (Fin (d j) → K)) : Module.End K ((∀ i : ι, Fin (d i)) → K) where
  toFun v α := ∑ x : Fin (d j), f (Pi.single x 1) (α j) * v (Function.update α j x)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem dCoordAct_apply {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f : Module.End K (Fin (d j) → K)) (v : (∀ i : ι, Fin (d i)) → K) (α : ∀ i : ι, Fin (d i)) :
    dCoordAct d j f v α = ∑ x : Fin (d j), f (Pi.single x 1) (α j) * v (Function.update α j x) := rfl
@[simp] theorem dCoordAct_one {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) : dCoordAct (K := K) d j 1 = 1 := depAct_one d j
theorem dCoordAct_mul {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f g : Module.End K (Fin (d j) → K)) : dCoordAct d j (f * g) = dCoordAct d j f * dCoordAct d j g := depAct_mul d j f g
theorem dCoordAct_pow {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) (f : Module.End K (Fin (d j) → K)) (n : ℕ) : dCoordAct d j (f ^ n) = dCoordAct d j f ^ n := depAct_pow d j f n
theorem dCoordAct_comm {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (f : Module.End K (Fin (d j₁) → K)) (g : Module.End K (Fin (d j₂) → K)) :
    Commute (dCoordAct d j₁ f) (dCoordAct d j₂ g) := depAct_comm d hne f g
theorem dCoordAct_pairwise {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (f : ∀ j : ι, Module.End K (Fin (d j) → K)) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun j ↦ dCoordAct d j (f j)) := depAct_pairwise d f S

/-- Concrete model of cyclic tensor induction `Ten_H^G(V)` on `(Fin p → I) → K`. -/
@[expose] def tenOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (h : Module.End K (I → K)) :
    Module.End K ((Fin p → I) → K) := coordAct ⟨0, (Fact.out : p.Prime).pos⟩ h * cycShiftTuple K p I
@[simp] theorem tenOp_apply (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (h : Module.End K (I → K)) (v : (Fin p → I) → K) (α : Fin p → I) :
    tenOp K p h v α = ∑ x : I, h (Pi.single x 1) (α ⟨0, (Fact.out : p.Prime).pos⟩) * v (Function.update α ⟨0, (Fact.out : p.Prime).pos⟩ x ∘ cycPerm p (Fact.out : p.Prime).pos) := by
  simp [tenOp, Module.End.mul_apply, coordAct_apply, cycShiftTuple_apply]

theorem tenOp_pow_le (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (h : Module.End K (I → K)) :
    ∀ k ≤ p, tenOp K p h ^ k = ((Finset.univ.filter fun j : Fin p ↦ j.1 < k).noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h _)) * cycShiftTuple K p I ^ k := by
  have hp : p.Prime := Fact.out; let σ := cycPerm p hp.pos
  have hshift : ∀ S : Finset (Fin p), cycShiftTuple K p I * S.noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h S) =
      (S.map σ.toEmbedding).noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h _) * cycShiftTuple K p I := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.map_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [Finset.mem_map, ha]), ← mul_assoc, cycShiftTuple_comm_coordAct p a h, mul_assoc, ih, ← mul_assoc]
  intro k; induction k with
  | zero => intro _; simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega]
  | succ k ih =>
    intro hk; rw [pow_succ', ih (by omega), show tenOp K p h = coordAct ⟨0, hp.pos⟩ h * cycShiftTuple K p I from rfl, mul_assoc, ← mul_assoc (cycShiftTuple K p I), hshift, mul_assoc, ← pow_succ', ← mul_assoc]
    have hmap : (Finset.univ.filter fun j : Fin p ↦ j.1 < k).map σ.toEmbedding = Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 < k + 1 := by
      ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; change 1 ≤ (a.1 + 1) % p ∧ (a.1 + 1) % p < k + 1; rw [Nat.mod_eq_of_lt (by omega)]; omega,
        fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - 1, by omega⟩, by dsimp; omega, Fin.ext <| by change (j.1 - 1 + 1) % p = j.1; rw [Nat.sub_add_cancel h1, Nat.mod_eq_of_lt j.2]⟩⟩
    have hins : (Finset.univ.filter fun j : Fin p ↦ j.1 < k + 1) = insert ⟨0, hp.pos⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 < k + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    congr 1; rw [Finset.noncommProd_congr hins (fun _ _ ↦ rfl), Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp), Finset.noncommProd_congr hmap (fun _ _ ↦ rfl)]

theorem tenOp_pow_p (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (h : Module.End K (I → K)) :
    tenOp K p h ^ p = Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h) (coordAct_pairwise h _) := by
  rw [tenOp_pow_le p h p le_rfl, cycShiftTuple_pow_p, mul_one]; exact Finset.noncommProd_congr (by ext j; simp [j.2]) fun _ _ ↦ rfl
theorem tenOp_pow_mul_eq_one (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} {s : ℕ} (hs : h ^ s = 1) :
    tenOp K p h ^ (p * s) = 1 := by
  rw [pow_mul, tenOp_pow_p, noncommProd_pow, Finset.noncommProd_eq_pow_card _ _ _ 1 fun j _ ↦ by rw [← coordAct_pow, hs, coordAct_one], one_pow]
theorem tenOp_inflation (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*} [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} {k : ℕ} (hk : (h - 1) ^ (p ^ k) = 0) :
    (tenOp K p h - 1) ^ (p ^ (k + 1)) = 0 := by
  have hh : h ^ (p ^ k) = 1 := sub_eq_zero.mp ((sub_one_pow_prime_pow p h k).symm.trans hk)
  rw [sub_one_pow_prime_pow p _ (k + 1), pow_succ', tenOp_pow_mul_eq_one p hh, sub_self]

/-! ### 2. Conjugacy invariance of `tenOp` -/
noncomputable def tenOpConjEquiv (p : ℕ) {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : (I → K) ≃ₗ[K] (J → K)) :
    ((Fin p → I) → K) ≃ₗ[K] ((Fin p → J) → K) :=
  LinearEquiv.ofLinearMap (tenProdFam (fun _ : Fin p ↦ e.toLinearMap)) (tenProdFam (fun _ : Fin p ↦ e.symm.toLinearMap))
    (by rw [← tenProdFam_comp, show (fun _ : Fin p ↦ e.toLinearMap.comp e.symm.toLinearMap) = fun _ ↦ 1 from funext fun _ ↦ LinearMap.ext fun x ↦ e.apply_symm_apply x, tenProdFam_id]; rfl)
    (by rw [← tenProdFam_comp, show (fun _ : Fin p ↦ e.symm.toLinearMap.comp e.toLinearMap) = fun _ ↦ 1 from funext fun _ ↦ LinearMap.ext fun x ↦ e.symm_apply_apply x, tenProdFam_id]; rfl)

theorem tenOp_conj (p : ℕ) [Fact p.Prime] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {h₁ : Module.End K (I → K)} {h₂ : Module.End K (J → K)} (e : (I → K) ≃ₗ[K] (J → K)) (he : ∀ x, e (h₁ x) = h₂ (e x)) (v : (Fin p → I) → K) :
    tenOpConjEquiv p e (tenOp K p h₁ v) = tenOp K p h₂ (tenOpConjEquiv p e v) := by
  have hp : p.Prime := Fact.out; have hcomp : e.toLinearMap.comp h₁ = h₂.comp e.toLinearMap := LinearMap.ext he
  have hcoord : (tenProdFam (fun _ : Fin p ↦ e.toLinearMap)).comp (coordAct ⟨0, hp.pos⟩ h₁) = (coordAct ⟨0, hp.pos⟩ h₂).comp (tenProdFam (fun _ : Fin p ↦ e.toLinearMap)) := by
    rw [coordAct_eq_tenProdFam, coordAct_eq_tenProdFam, ← tenProdFam_comp, ← tenProdFam_comp]; congr 1; funext j; split_ifs <;> simp [hcomp]
  change tenProdFam (fun _ : Fin p ↦ e.toLinearMap) (coordAct ⟨0, hp.pos⟩ h₁ (cycShiftTuple K p I v)) = coordAct ⟨0, hp.pos⟩ h₂ (cycShiftTuple K p J (tenProdFam (fun _ : Fin p ↦ e.toLinearMap) v))
  rw [← LinearMap.comp_apply, hcoord, LinearMap.comp_apply, tenProdFam_const_cycShift hp.pos]; rfl

theorem blockCount_tenOp_conj (p : ℕ) [Fact p.Prime] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {h₁ : Module.End K (I → K)} {h₂ : Module.End K (J → K)} (e : (I → K) ≃ₗ[K] (J → K)) (he : ∀ x, e (h₁ x) = h₂ (e x)) (c : ℕ) :
    blockCount (tenOp K p h₁) c = blockCount (tenOp K p h₂) c := blockCount_conj _ _ (tenOpConjEquiv p e) (tenOp_conj p e he) c

/-! ### 3. Prime-power freeness and the Ten–Heller Lemma -/
theorem tenOp_jordanBlock_prime_pow_free (p : ℕ) [Fact p.Prime] [CharP K p] {i : ℕ} (hi : 1 ≤ i) (c : ℕ) (hc : c ≠ p * p ^ i) :
    blockCount (tenOp K p (jordanBlock K (p ^ i))) c = 0 := by
  have hp : p.Prime := Fact.out; let q := p ^ i; haveI : NeZero q := instNeZeroPrimePow p i; let σ := cycPerm p hp.pos
  rw [blockCount_tenOp_conj p (cycOpEquiv K p i) (cycOpEquiv_map p i) c]
  let τ : Equiv.Perm (Fin p → ZMod q) :=
    ⟨fun α j ↦ if j.1 = 0 then α (σ.symm ⟨0, hp.pos⟩) + 1 else α (σ.symm j),
     fun α j ↦ if σ j = ⟨0, hp.pos⟩ then α ⟨0, hp.pos⟩ - 1 else α (σ j),
     fun α ↦ funext fun j ↦ by by_cases h : σ j = ⟨0, hp.pos⟩; · simp only [h, ↓reduceIte, add_sub_cancel_right]; rw [show σ.symm ⟨0, hp.pos⟩ = j by rw [← h]; simp]; · simp [h, show (σ j).1 ≠ 0 from fun h0 ↦ h (Fin.ext h0)],
     fun α ↦ funext fun j ↦ by by_cases h : j.1 = 0; · have hj : j = ⟨0, hp.pos⟩ := Fin.ext h; subst hj; simp; · simp [h, show j ≠ ⟨0, hp.pos⟩ from fun h0 ↦ h (congrArg Fin.val h0)]⟩
  have hten_eq : tenOp K p (cycOp K q) = permOp K τ := LinearMap.ext fun v ↦ funext fun α ↦ by
    rw [tenOp_apply, permOp_apply, Finset.sum_eq_single (α ⟨0, hp.pos⟩ - 1) (fun x _ hne ↦ by rw [cycOp_single, Pi.single_eq_of_ne fun h ↦ hne (eq_sub_of_add_eq h.symm), zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h),
      cycOp_single, sub_add_cancel, Pi.single_eq_same, one_mul]
    congr 1; funext j; change Function.update α ⟨0, hp.pos⟩ (α ⟨0, hp.pos⟩ - 1) (σ j) = _; by_cases h : σ j = ⟨0, hp.pos⟩ <;> simp [h, τ]
  have hτ_sum : ∀ α : Fin p → ZMod q, ∑ j : Fin p, τ α j = (∑ j : Fin p, α j) + 1 := fun α ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show τ α j = α (σ.symm j) + if j = ⟨0, hp.pos⟩ then 1 else 0 by
      by_cases hj : j = ⟨0, hp.pos⟩; · subst hj; simp [τ]; · simp [τ, hj, show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)],
      Finset.sum_add_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; congr 1; exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  have hτ_pow_sum : ∀ t (α : Fin p → ZMod q), ∑ j : Fin p, (τ ^ t) α j = (∑ j : Fin p, α j) + (t : ZMod q) := fun t ↦ by
    induction t with | zero => intro _; simp | succ t ih => intro α; rw [pow_succ', Equiv.Perm.mul_apply, hτ_sum, ih, Nat.cast_succ, add_assoc]
  have hτ_pow_le : ∀ k ≤ p, ∀ (α : Fin p → ZMod q) j, (τ ^ k) α j = α ((σ ^ k).symm j) + if j.1 < k then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro _ _ _; simp; rfl
    | succ k ih =>
      intro hk α j; rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, hp.pos⟩ := Fin.ext hj0; subst hj; change (τ ^ k) α (σ.symm ⟨0, hp.pos⟩) + 1 = _
        rw [ih (by omega), if_neg (by rw [cycPerm_symm_val, if_pos rfl]; omega), if_pos (Nat.succ_pos k), add_zero]; congr 2
      · change (if j.1 = 0 then _ else (τ ^ k) α (σ.symm j)) = _; rw [if_neg hj0, ih (by omega), show (σ.symm j).1 < k ↔ j.1 < k + 1 by rw [cycPerm_symm_val, if_neg hj0]; omega]; congr 2
  have hτ_pow_pmul : ∀ k (α : Fin p → ZMod q) j, (τ ^ (p * k)) α j = α j + (k : ZMod q) := fun k ↦ by
    induction k with | zero => intro _ _; simp | succ k ih => intro α j; rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, hτ_pow_le p le_rfl, cycPerm_pow_self]; simp [j.2, Nat.cast_succ]; ring
  have hτ_ord : τ ^ (p ^ (i + 1)) = 1 := Equiv.ext fun α ↦ funext fun j ↦ by rw [pow_succ', hτ_pow_pmul, ZMod.natCast_self, add_zero]; rfl
  have hfree : ∀ α (t : Fin (p ^ (i + 1))), 0 < t.1 → (τ ^ t.1) α ≠ α := fun α t ht hfix ↦ by
    have hsum := congrArg (fun f : Fin p → ZMod q ↦ ∑ j : Fin p, f j) hfix; rw [hτ_pow_sum] at hsum
    have ht0 : (t.1 : ZMod q) = 0 := by have := sub_eq_zero.mpr hsum; rwa [add_sub_cancel_left] at this
    obtain ⟨k, hk⟩ := dvd_trans (dvd_pow_self p (by omega : i ≠ 0)) ((ZMod.natCast_eq_zero_iff t.1 q).mp ht0)
    have hfix0 := congrFun hfix ⟨0, hp.pos⟩; rw [hk, hτ_pow_pmul] at hfix0
    have hk0 : (k : ZMod q) = 0 := by have := sub_eq_zero.mpr hfix0; rwa [add_sub_cancel_left] at this
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have hle : p * q ≤ p * k := Nat.mul_le_mul_left p (Nat.le_of_dvd hk_pos ((ZMod.natCast_eq_zero_iff k q).mp hk0))
    have hlt : t.1 < p * q := by simpa [pow_succ'] using t.2
    omega
  rw [hten_eq]; exact (permOp_free_of_free_action (K := K) p (i + 1) τ hτ_ord hfree).2 c (by simpa [pow_succ'] using hc)

/-- **Ten–Heller Lemma** (block counts): `tenOp K p (jordanBlock K (p^i - 1))` has one block of size `p * p^i - 1` and all other blocks of size `p * p^i`. -/
theorem tenHeller_J_sub_one_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) (c : ℕ) (hc : c ≠ p * p ^ i) :
    blockCount (tenOp K p (jordanBlock K (p ^ i - 1))) c = if c = p * p ^ i - 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out; let q := p ^ i; have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hq_pos : 0 < q := by omega; let m := p - 1; have hm_succ : m + 1 = p := Nat.sub_add_cancel hp.one_le
  let e0 : (koszulIdx p q 0 → K) ≃ₗ[K] ((Fin p → Fin q) → K) :=
    { toFun := fun v α ↦ v ⟨(∅, α), by simp⟩, invFun := fun w x ↦ w x.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ congrArg v (Subtype.ext (Prod.ext (Finset.card_eq_zero.mp x.2.1).symm rfl)), right_inv := fun _ ↦ rfl }
  have he0 : ∀ v, e0 (koszulOp K p q 0 v) = tenOp K p (jordanBlock K q) (e0 v) := fun v ↦ funext fun α ↦ by
    rw [tenOp_apply]; dsimp only [e0, koszulOp, mkKShift, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.notMem_empty, ↓reduceIte, one_mul, IsEmpty.forall_iff, ↓reduceDIte]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hC0_zero : (koszulOp K p q 0 - 1) ^ (p * q) = 0 := LinearMap.ext fun v ↦ e0.injective <| by
    rw [pow_sub_one_conj e0 he0, map_zero, show (tenOp K p (jordanBlock K q) - 1) ^ (p * q) = 0 by
      simpa [pow_succ'] using tenOp_inflation (K := K) p (k := i) (h := jordanBlock K q) (by rw [jordanBlock_sub_one, shift_pow_self]), LinearMap.zero_apply]
  have hC0_free : ∀ d, d ≠ p * q → blockCount (koszulOp K p q 0) d = 0 := fun d hd ↦ by rw [blockCount_conj _ _ e0 he0 d]; exact tenOp_jordanBlock_prime_pow_free p hi d hd
  let eP : (koszulIdx p q (m + 1) → K) ≃ₗ[K] ((Fin p → Fin (q - 1)) → K) :=
    { toFun := fun v α ↦ v ⟨(Finset.univ, fun j ↦ ⟨(α j).1, by have := (α j).2; omega⟩), ⟨by rw [Finset.card_univ, Fintype.card_fin, hm_succ], fun j _ ↦ (α j).2⟩⟩
      invFun := fun w x ↦ have hu : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by rw [x.2.1, hm_succ, Fintype.card_fin]); w fun j ↦ ⟨(x.1.2 j).1, x.2.2 j (hu.symm ▸ Finset.mem_univ j)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun w ↦ funext fun _ ↦ congrArg w (funext fun _ ↦ Fin.ext rfl)
      left_inv := fun v ↦ funext fun x ↦ by have hu : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by rw [x.2.1, hm_succ, Fintype.card_fin]); exact congrArg v (Subtype.ext (Prod.ext hu.symm (funext fun _ ↦ Fin.ext rfl))) }
  have hsgn_p : (-1 : K) ^ m = 1 := by obtain ⟨k, hk⟩ := hp_odd; rw [show m = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
  have heP : ∀ v, eP (koszulOp K p q (m + 1) v) = tenOp K p (jordanBlock K (q - 1)) (eP v) := fun v ↦ funext fun α ↦ by
    rw [tenOp_apply]; dsimp only [eP, koszulOp, mkKShift, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.mem_univ, ↓reduceIte, Nat.add_sub_cancel, hsgn_p, one_mul, true_implies]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : Fin q ↦ x.1 < q - 1))]
    · symm; refine Finset.sum_bij (fun x _ ↦ (⟨x.1, by have := x.2; omega⟩ : Fin q)) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h)) (fun y hy ↦ ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun x _ ↦ by
          simp only [x.2, ↓reduceDIte]; rw [jordanBlock_sub_eq hq2 x (α ⟨0, hp.pos⟩)]
          congr 2; refine Subtype.ext (Prod.ext (by ext a; simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]; exact ⟨cycPerm p hp.pos a, Equiv.symm_apply_apply _ _⟩)
            (funext fun j ↦ Fin.ext <| by by_cases h0 : cycPerm p hp.pos j = ⟨0, hp.pos⟩ <;> simp [h0]))
    · intro x _ hx; simp [show ¬ x.1 < q - 1 from fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
  let Syz : ∀ r, Submodule K (koszulIdx p q r → K) | 0 => LinearMap.ker (koszulAug K p q hq_pos) | r + 1 => LinearMap.ker (koszulDiff K p q r)
  have hSyz_inv : ∀ r v, v ∈ Syz r → koszulOp K p q r v ∈ Syz r := fun r v hv ↦ by
    cases r with | zero => rw [Syz, LinearMap.mem_ker] at hv ⊢; rw [koszulAug_comm p hq2, hv] | succ r => rw [Syz, LinearMap.mem_ker] at hv ⊢; rw [koszulDiff_comm p hq2 r, hv, map_zero]
  let uZ (r : ℕ) : Module.End K (Syz r) := LinearMap.restrict (koszulOp K p q r) (hSyz_inv r)
  have hrange_Syz : ∀ r, LinearMap.range (koszulDiff K p q r) = Syz r := fun r ↦ by cases r with | zero => exact koszul_exact_zero p hq2 | succ r => exact koszul_exact_succ p r
  have hZ_bc : ∀ r < p, ∀ j, 1 ≤ j → j < p * q → blockCount (uZ r) j = if Even r then (if j = p * q - 1 then 1 else 0) else (if j = 1 then 1 else 0) := by
    intro r; induction r with
    | zero =>
      intro _ j hj1 hjlt
      have hH := (heller_shift_blockCount (fA := uZ 0) (fB := (1 : Module.End K K)) (Syz 0).subtype (koszulAug K p q hq_pos) Subtype.val_injective
        (fun a ↦ ⟨Pi.single ⟨(∅, fun _ ↦ ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩), by simp⟩ a, by simp [koszulAug]⟩)
        (by simp [Syz]) (fun _ ↦ rfl) (fun v ↦ koszulAug_comm p hq2 v) hC0_zero hC0_free).1 j hj1 hjlt
      rw [hH, blockCount_one, Module.finrank_self]; simp only [even_zero, ↓reduceIte]
      have hiff : p * q - j = 1 ↔ j = p * q - 1 := by omega; by_cases h : j = p * q - 1 <;> simp [h, hiff.mpr, mt hiff.mp]
    | succ r ih =>
      intro hrp j hj1 hjlt
      let π : (koszulIdx p q (r + 1) → K) →ₗ[K] Syz r := LinearMap.codRestrict (Syz r) (koszulDiff K p q r) fun v ↦ hrange_Syz r ▸ ⟨v, rfl⟩
      obtain ⟨hCr0, hCr_free⟩ := koszulOp_free_of_lt (K := K) p hi (Nat.succ_pos r) hrp
      have hH := (heller_shift_blockCount (fA := uZ (r + 1)) (fB := uZ r) (Syz (r + 1)).subtype π Subtype.val_injective
        (fun ⟨w, hw⟩ ↦ let ⟨v, hv⟩ := hrange_Syz r ▸ hw; ⟨v, Subtype.ext hv⟩)
        (by rw [Submodule.range_subtype]; ext v; simp [π, Syz, Subtype.ext_iff]) (fun _ ↦ rfl) (fun v ↦ Subtype.ext (koszulDiff_comm p hq2 r v)) hCr0 hCr_free).1 j hj1 hjlt
      rw [hH, ih (by omega) (p * q - j) (by omega) (by omega)]
      by_cases he : Even r
      · have hnot : ¬ Even (r + 1) := by obtain ⟨k, rfl⟩ := he; intro ⟨l, hl⟩; omega
        simp only [he, hnot, ↓reduceIte]; have hiff : p * q - j = p * q - 1 ↔ j = 1 := by omega; by_cases h : j = 1 <;> simp [h, hiff.mpr, mt hiff.mp]
      · have he' : Even (r + 1) := by rcases Nat.even_or_odd r with h | ⟨k, rfl⟩; exact absurd h he; exact ⟨k + 1, by omega⟩
        simp only [he, he', ↓reduceIte]; have hiff : p * q - j = 1 ↔ j = p * q - 1 := by omega; by_cases h : j = p * q - 1 <;> simp [h, hiff.mpr, mt hiff.mp]
  let eTop : (koszulIdx p q (m + 1) → K) ≃ₗ[K] Syz m := LinearEquiv.ofBijective
    (LinearMap.codRestrict (Syz m) (koszulDiff K p q m) fun v ↦ hrange_Syz m ▸ ⟨v, rfl⟩)
    ⟨fun _ _ h ↦ koszulDiff_top_injective p (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ let ⟨v, hv⟩ := hrange_Syz m ▸ hw; ⟨v, Subtype.ext hv⟩⟩
  have hten_zero : (tenOp K p (jordanBlock K (q - 1)) - 1) ^ (p * q) = 0 := by
    simpa [pow_succ'] using tenOp_inflation (K := K) p (k := i) (h := jordanBlock K (q - 1)) (by rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le (Nat.sub_le q 1))
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp [show (0 : ℕ) ≠ p * q - 1 by have := hp.two_le; omega]
  · by_cases hlt : c < p * q
    · rw [← blockCount_conj _ _ eP heP c, blockCount_conj _ _ eTop (fun v ↦ Subtype.ext (koszulDiff_comm p hq2 m v)) c,
        hZ_bc m (by omega) c hc0 hlt, if_pos (by obtain ⟨k, hk⟩ := hp_odd; exact ⟨k, by omega⟩)]
    · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hten_zero (by omega), if_neg (by have := hp.two_le; omega)]

/-- **Ten–Heller Lemma** (`SameModIp` form): `tenOp K p (jordanBlock K (p^i - 1)) ≡ jordanBlock K (p * p^i - 1) (mod I_p)`. -/
theorem tenHeller_J_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {i : ℕ} (hi : 1 ≤ i) :
    SameModIp p (tenOp K p (jordanBlock K (p ^ i - 1))) (jordanBlock K (p * p ^ i - 1)) := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p * p ^ i - 1 := by have : 2 ≤ p * p ^ i := le_trans hp.two_le (Nat.le_mul_of_pos_right p (pow_pos hp.pos i)); omega
  intro c hc; rw [tenHeller_J_sub_one_blockCount p hp_odd hi c (fun h ↦ hc (h ▸ dvd_mul_right p (p ^ i))), blockCount_jordanBlock K hpos c]

end

end OddPJordan
