module

public import JordanCore.Defs
public import JordanCore.Exterior
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.MatrixRank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

set_option linter.style.header false

/-!
# Barrier B-A (Lie-Algebra / Primitive-Hopf Filter) and Gysin Offset Arithmetic

Formalizes the verified Lie-algebra / primitive-Hopf obstructions on top of
`JordanCore.{Exterior, MatrixRank}`:

1. **Gysin offset arithmetic (`gysin_offset_arithmetic`)**: centered strings in Gysin sub/quotient
   shift to offsets `+p` and `p - d` (`-7` at `(5, 12)` and `-11` at `(3, 14)`).
2. **Weight grading (`extWeight`, `extWeightSubspace`, `derivationExt_shift_basis`,
   `derivationExt_shift_mem_weightSubspace`, `graded_string_top_bottom_weight`)**: links
   `JordanCore.gradedOffset` directly to the weight grading on `⋀[K]^a (Fin d → K)` under
   `derivationExt a (shift K d)`.
3. **Barrier B-A (`barrier_BA_lie_fails_char3`, `barrier_BA_lie_halfSpin_equal_J8_char3`)**:
   over any field `K` of characteristic `3`, exact weight-graded ranks certified by
   `JordanCore.MatrixRank` (`TauCeti.rowReduce`) establish:
   - on `Λ^3(K^6)`, `D = derivationExt 3 (shift K 6)` has Jordan type `2 J_7 ⊕ J_6`
     (violating `HasParity 3 (1 + D) 0`), whereas `U = extMap 3 (jordanBlock K 6)` has
     `1 ≤ rankSeq U 7`;
   - on `J_8`, `oneAddDerivationExtEven K 8` and `oneAddDerivationExtOdd K 8` both have Jordan
     type `4 J_1 ⊕ 2 J_8 ⊕ 12 J_9` and are `K[D]`-isomorphic.
-/

namespace OddPBarriers

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

/-! ### Basis action of `derivationExt a (shift K d)` (`m = 1`, swap-free) -/

private lemma shift_pow_basis {d m : ℕ} (i : Fin d) :
    (shift K d ^ m) (Pi.basisFun K (Fin d) i) =
      if h : m ≤ i.1 then Pi.basisFun K (Fin d) ⟨i.1 - m, by omega⟩ else 0 := by
  funext j; rw [shift_pow_apply]; simp only [Pi.basisFun_apply]
  by_cases hi : m ≤ i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hlt : j.1 + m < d
    · simp only [hlt, ↓reduceDIte]
      by_cases hji : j.1 + m = i.1
      · rw [show (⟨j.1 + m, hlt⟩ : Fin d) = i from Fin.ext hji,
          show j = ⟨i.1 - m, by omega⟩ from Fin.ext (by dsimp; omega),
          Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h ↦ hji (congrArg Fin.val h)),
          Pi.single_eq_of_ne (fun h ↦ hji (by have := congrArg Fin.val h; dsimp at this; omega))]
    · simp only [hlt, ↓reduceDIte]
      rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := i.2; omega)]
  · simp only [hi, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hlt
    · rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    · rfl

private lemma card_insert_erase_subset {d a m : ℕ} (S : Set.powersetCard (Fin d) a) (x : Fin d)
    (hx : x ∈ S.1) (hmx : m ≤ x.1) (hnot : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1) :
    (insert (⟨x.1 - m, by omega⟩ : Fin d) (S.1.erase x)).card = a := by
  rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hx, S.2]
  have hpos : 1 ≤ S.1.card := Finset.one_le_card.mpr ⟨x, hx⟩
  rw [S.2] at hpos; omega

private lemma derivationExt_shift_basis_priv {d a : ℕ} (S : Set.powersetCard (Fin d) a) :
    derivationExt a (shift K d) ((Pi.basisFun K (Fin d)).exteriorPower a S) =
      ∑ x ∈ S.1.attach,
        if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
          (Pi.basisFun K (Fin d)).exteriorPower a
            ⟨insert ⟨x.1.1 - 1, by omega⟩ (S.1.erase x.1),
              card_insert_erase_subset S x.1 x.2 h.1 h.2⟩
        else 0 := by
  let b := Pi.basisFun K (Fin d)
  let e : Fin a ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm S
  have he_mem : ∀ j : Fin a, e j ∈ S.1 := fun j ↦ Finset.orderEmbOfFin_mem S.1 S.2 j
  have he_img : Finset.univ.image (fun j : Fin a ↦ e j) = S.1 := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ he_mem j, fun hz ↦ Finset.range_orderEmbOfFin S.1 S.2 ▸ hz⟩
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, derivationExt_ιMulti]
  refine Finset.sum_bij (fun j _ ↦ ⟨e j, he_mem j⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ e.injective (congrArg Subtype.val h))
    (fun x _ ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp (he_img.symm ▸ x.2);
      ⟨j, Finset.mem_univ _, Subtype.ext hj⟩) (fun j _ ↦ ?_)
  dsimp only
  have hsh := shift_pow_basis (K := K) (d := d) (m := 1) (e j)
  rw [pow_one] at hsh; simp only [Function.comp_apply, hsh]
  by_cases h1 : 1 ≤ (e j).1
  · rw [dif_pos h1]; set y : Fin d := ⟨(e j).1 - 1, by omega⟩
    by_cases hmemy : y ∈ S.1
    · rw [dif_neg (fun h ↦ h.2 hmemy)]
      rcases Finset.mem_image.mp (he_img.symm ▸ hmemy) with ⟨i, _, hi⟩
      have hij : i ≠ j := fun h ↦ by
        subst h; have := congrArg Fin.val hi.symm; dsimp [y] at this; omega
      exact (exteriorPower.ιMulti K a).map_eq_zero_of_eq _ (i := i) (j := j)
        (by rw [Function.update_of_ne hij, Function.update_self]; exact congrArg b hi) hij
    · rw [dif_pos ⟨h1, hmemy⟩]
      let T : Set.powersetCard (Fin d) a :=
        ⟨insert y (S.1.erase (e j)), card_insert_erase_subset S (e j) (he_mem j) h1 hmemy⟩
      let f : Fin a → Fin d := Function.update (fun i ↦ e i) j y
      have hf_mono : StrictMono f := fun i₁ i₂ hlt ↦ by
        change (f i₁).1 < (f i₂).1; dsimp only [f]
        by_cases h1j : i₁ = j
        · subst h1j; rw [Function.update_self, Function.update_of_ne (ne_of_gt hlt)]
          have : (e i₁).1 < (e i₂).1 := e.strictMono hlt; dsimp [y]; omega
        · by_cases h2j : i₂ = j
          · subst h2j; rw [Function.update_of_ne h1j, Function.update_self]
            have hlt' : (e i₁).1 < (e i₂).1 := e.strictMono hlt
            have hne : (e i₁).1 ≠ y.1 := fun h ↦ hmemy (Fin.ext h ▸ he_mem i₁)
            dsimp [y] at hne ⊢; omega
          · rw [Function.update_of_ne h1j, Function.update_of_ne h2j]; exact e.strictMono hlt
      have hf_mem : ∀ i : Fin a, f i ∈ T.1 := fun i ↦ by
        dsimp only [f, T]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact Finset.mem_insert_self y _
        · rw [Function.update_of_ne hij]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hij (e.injective h), he_mem i⟩)
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; congr 1; funext i
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rw [congrFun (Finset.orderEmbOfFin_unique (s := T.1) T.2 hf_mem hf_mono) i]
      by_cases hij : i = j
      · subst hij; simp [f]
      · simp [f, hij]
  · rw [dif_neg h1, dif_neg (fun h ↦ h1 h.1)]
    exact (exteriorPower.ιMulti K a).map_coord_zero j (Function.update_self j 0 _)

/-! ### Weight-graded `ZMod 3` `m = 1` matrices & `TauCeti.rowReduce` certificates -/

private def incTuplesFrom (start d : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | r + 1, w =>
    (List.range (d - start)).flatMap fun k ↦
      let x := start + k
      if x ≤ w then (incTuplesFrom (x + 1) d r (w - x)).map (x :: ·) else []

private def incTuples (r d w : ℕ) : List (List ℕ) := incTuplesFrom 0 d r w

private def flatTuples (r d : ℕ) : List (List ℕ) :=
  (List.finRange (r * d + 1)).flatMap fun w ↦ incTuples r d w.1

private def validTuple (r d w : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = r ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, x < d) ∧ L.sum = w)

private def checkTuples (r d : ℕ) : Bool :=
  decide ((flatTuples r d).Nodup ∧ (flatTuples r d).length = d.choose r) &&
  (List.finRange (r * d + 1)).all fun w ↦ (incTuples r d w.1).all (validTuple r d w.1)

private def lieStep1Entry (Lout Lin : List ℕ) : ZMod 3 :=
  if Lin.any (fun x ↦ decide (1 ≤ x ∧ x - 1 ∉ Lin ∧
    Lout = Lin.map fun y ↦ if y = x then x - 1 else y)) then 1 else 0

private def lieStep1Mat (r d w : ℕ) :
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + 1)).length) (ZMod 3) :=
  fun i j ↦ lieStep1Entry (incTuples r d w)[i] (incTuples r d (w + 1))[j]

private lemma pairwise_lt_eq_of_mem_iff {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with | nil => rfl | cons b _ => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a as ih =>
    cases L₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with rfl | habs
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with rfl | hbas
          · rfl
          · have := h₂.1 a habs; have := h₁.1 b hbas; omega
      subst hab; congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      have hx := hmem x; simp only [List.mem_cons] at hx
      exact ⟨fun hxa ↦ (hx.mp (Or.inr hxa)).resolve_left (fun h ↦ (h₁.1 x hxa).ne' h),
        fun hxb ↦ (hx.mpr (Or.inr hxb)).resolve_left (fun h ↦ (h₂.1 x hxb).ne' h)⟩

private lemma checkTuples_spec {r d : ℕ} (hchk : checkTuples r d = true) :
    (flatTuples r d).Nodup ∧ (flatTuples r d).length = d.choose r ∧
    ∀ (w : Fin (r * d + 1)) L, L ∈ incTuples r d w.1 →
      L.length = r ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, x < d) ∧ L.sum = w.1 := by
  rw [checkTuples, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  refine ⟨hchk.1.1, hchk.1.2, fun w L hL ↦ ?_⟩
  have h1 := List.all_eq_true.mp (hchk.2 w (List.mem_finRange w)) L hL
  exact of_decide_eq_true h1

private def tupleToPowerset {r d : ℕ} (hchk : checkTuples r d = true)
    (p : Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length) : Set.powersetCard (Fin d) r :=
  let L := (incTuples r d p.1.1)[p.2]
  have hspec := (checkTuples_spec hchk).2.2 p.1 L (List.getElem_mem p.2.2)
  ⟨(L.attach.map fun x ↦ (⟨x.1, hspec.2.2.1 x.1 x.2⟩ : Fin d)).toFinset, by
    have hnod : (L.attach.map fun x ↦ (⟨x.1, hspec.2.2.1 x.1 x.2⟩ : Fin d)).Nodup :=
      (List.nodup_attach.mpr (hspec.2.1.imp ne_of_lt)).map fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    rw [List.toFinset_card_of_nodup hnod, List.length_map, List.length_attach, hspec.1]⟩

private lemma mem_tupleToPowerset_iff {r d : ℕ} (hchk : checkTuples r d = true)
    (p : Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length) (x : Fin d) :
    x ∈ (tupleToPowerset hchk p).1 ↔ x.1 ∈ (incTuples r d p.1.1)[p.2] := by
  simp only [tupleToPowerset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, hf⟩ ↦ congrArg Fin.val hf ▸ ha, fun hx ↦ ⟨x.1, hx, rfl⟩⟩

private lemma weight_tupleToPowerset {r d : ℕ} (hchk : checkTuples r d = true)
    (p : Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length) :
    (∑ x ∈ (tupleToPowerset hchk p).1, x.1) = p.1.1 := by
  set L := (incTuples r d p.1.1)[p.2]
  have hspec := (checkTuples_spec hchk).2.2 p.1 L (List.getElem_mem p.2.2)
  have hnod : (L.attach.map fun x ↦ (⟨x.1, hspec.2.2.1 x.1 x.2⟩ : Fin d)).Nodup :=
    (List.nodup_attach.mpr (hspec.2.1.imp ne_of_lt)).map fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  change ∑ x ∈ (L.attach.map fun x ↦ (⟨x.1, hspec.2.2.1 x.1 x.2⟩ : Fin d)).toFinset, x.1 = p.1.1
  rw [List.sum_toFinset _ hnod, List.map_map]
  have heq : (L.attach.map (Fin.val ∘ fun x ↦ (⟨x.1, hspec.2.2.1 x.1 x.2⟩ : Fin d))) = L := by
    simp [Function.comp_def]
  rw [heq, hspec.2.2.2]

private noncomputable def tupleIdxEquiv {r d : ℕ} (hchk : checkTuples r d = true) :
    (Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length) ≃ Set.powersetCard (Fin d) r := by
  have hspec := checkTuples_spec hchk
  have hinj : Function.Injective (tupleToPowerset hchk) := fun ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hEq ↦ by
    have h1 := hspec.2.2 w₁ _ (List.getElem_mem i₁.2)
    have h2 := hspec.2.2 w₂ _ (List.getElem_mem i₂.2)
    have hLeq : (incTuples r d w₁.1)[i₁] = (incTuples r d w₂.1)[i₂] :=
      pairwise_lt_eq_of_mem_iff h1.2.1 h2.2.1 fun x ↦ by
        by_cases hxd : x < d
        · rw [← mem_tupleToPowerset_iff hchk ⟨w₁, i₁⟩ ⟨x, hxd⟩,
            ← mem_tupleToPowerset_iff hchk ⟨w₂, i₂⟩ ⟨x, hxd⟩, hEq]
        · exact ⟨fun h ↦ absurd (h1.2.2.1 x h) hxd, fun h ↦ absurd (h2.2.2.1 x h) hxd⟩
    have hw : w₁ = w₂ := Fin.ext (by rw [← h1.2.2.2, ← h2.2.2.2, hLeq])
    subst hw
    have hnod : (incTuples r d w₁.1).Nodup :=
      (List.nodup_flatMap.mp hspec.1).1 w₁ (List.mem_finRange w₁)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hLeq)))
  have hcard : Fintype.card (Σ w : Fin (r * d + 1), Fin (incTuples r d w.1).length) =
      Fintype.card (Set.powersetCard (Fin d) r) := by
    have hB := Module.finrank_eq_card_basis ((Pi.basisFun (ZMod 3) (Fin d)).exteriorPower r)
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun] at hB
    rw [Fintype.card_sigma, ← hB, ← hspec.2.1, flatTuples, List.length_flatMap]
    simp only [Fintype.card_fin]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
  exact Equiv.ofBijective (tupleToPowerset hchk)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

private noncomputable def extWeightEquiv (K : Type*) [Field K] {r d : ℕ}
    (hchk : checkTuples r d = true) :
    (⋀[K]^r (Fin d → K)) ≃ₗ[K] (∀ w : Fin (r * d + 1), Fin (incTuples r d w.1).length → K) :=
  (((Pi.basisFun K (Fin d)).exteriorPower r).equivFun.trans
    (LinearEquiv.funCongrLeft K K (tupleIdxEquiv hchk))).trans
    { toFun := fun f w i ↦ f ⟨w, i⟩, invFun := fun g p ↦ g p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma extWeightEquiv_basis {r d : ℕ} (hchk : checkTuples r d = true)
    (S : Set.powersetCard (Fin d) r) (w : Fin (r * d + 1)) (i : Fin (incTuples r d w.1).length) :
    extWeightEquiv K hchk ((Pi.basisFun K (Fin d)).exteriorPower r S) w i =
      if tupleToPowerset hchk ⟨w, i⟩ = S then 1 else 0 := by
  change ((Pi.basisFun K (Fin d)).exteriorPower r).equivFun
    ((Pi.basisFun K (Fin d)).exteriorPower r S) (tupleToPowerset hchk ⟨w, i⟩) = _
  rw [Basis.equivFun_self]; simp [eq_comm]

private lemma extWeightEquiv_derivationExt_shift [CharP K 3] {r d : ℕ}
    (hchk : checkTuples r d = true) (x : ⋀[K]^r (Fin d → K)) (w : Fin (r * d + 1)) :
    extWeightEquiv K hchk (derivationExt r (shift K d) x) w =
      if h : w.1 + 1 < r * d + 1 then
        ((lieStep1Mat r d w.1).map (ZMod.castHom (dvd_refl 3) K)).mulVec
          (extWeightEquiv K hchk x ⟨w.1 + 1, h⟩)
      else 0 := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  let L₁ : (⋀[K]^r (Fin d → K)) →ₗ[K] (Fin (incTuples r d w.1).length → K) :=
    (LinearMap.proj w).comp ((extWeightEquiv K hchk).toLinearMap.comp (derivationExt r (shift K d)))
  let L₂ : (⋀[K]^r (Fin d → K)) →ₗ[K] (Fin (incTuples r d w.1).length → K) :=
    if h : w.1 + 1 < r * d + 1 then
      ((lieStep1Mat r d w.1).map φ).mulVecLin.comp
        ((LinearMap.proj (⟨w.1 + 1, h⟩ : Fin (r * d + 1))).comp (extWeightEquiv K hchk).toLinearMap)
    else 0
  suffices hL : L₁ = L₂ by
    have hx := LinearMap.congr_fun hL x; dsimp only [L₁, L₂] at hx
    by_cases h : w.1 + 1 < r * d + 1 <;> [rw [dif_pos h] at hx ⊢; rw [dif_neg h] at hx ⊢] <;> exact hx
  apply ((Pi.basisFun K (Fin d)).exteriorPower r).ext; intro S
  have hL2 : L₂ ((Pi.basisFun K (Fin d)).exteriorPower r S) =
      if h : w.1 + 1 < r * d + 1 then
        ((lieStep1Mat r d w.1).map φ).mulVec
          (extWeightEquiv K hchk ((Pi.basisFun K (Fin d)).exteriorPower r S) ⟨w.1 + 1, h⟩)
      else 0 := by
    dsimp only [L₂]; by_cases h : w.1 + 1 < r * d + 1 <;> [rw [dif_pos h, dif_pos h]; rw [dif_neg h, dif_neg h]] <;> rfl
  rw [hL2]; funext i
  change extWeightEquiv K hchk (derivationExt r (shift K d)
    ((Pi.basisFun K (Fin d)).exteriorPower r S)) w i = _
  rw [derivationExt_shift_basis_priv S, map_sum]; simp only [Finset.sum_apply]
  let T : Set.powersetCard (Fin d) r := tupleToPowerset hchk ⟨w, i⟩
  have hT_w : ∑ u ∈ T.1, u.1 = w.1 := weight_tupleToPowerset hchk ⟨w, i⟩
  have hLHS : ∀ z ∈ S.1.attach,
      extWeightEquiv K hchk (if h : 1 ≤ z.1.1 ∧ (⟨z.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
          (Pi.basisFun K (Fin d)).exteriorPower r
            ⟨insert ⟨z.1.1 - 1, by omega⟩ (S.1.erase z.1), card_insert_erase_subset S z.1 z.2 h.1 h.2⟩
        else 0) w i =
      if 1 ≤ z.1.1 ∧ (⟨z.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 ∧
          T.1 = insert ⟨z.1.1 - 1, by omega⟩ (S.1.erase z.1) then (1 : K) else 0 := fun z _ ↦ by
    by_cases h1 : 1 ≤ z.1.1 ∧ (⟨z.1.1 - 1, by omega⟩ : Fin d) ∉ S.1
    · rw [dif_pos h1, extWeightEquiv_basis]
      by_cases h2 : T.1 = insert ⟨z.1.1 - 1, by omega⟩ (S.1.erase z.1)
      · rw [if_pos (Subtype.ext h2), if_pos ⟨h1.1, h1.2, h2⟩]
      · rw [if_neg (fun h ↦ h2 (congrArg Subtype.val h)), if_neg (fun h ↦ h2 h.2.2)]
    · rw [dif_neg h1, map_zero, Pi.zero_apply, Pi.zero_apply, if_neg (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
  rw [Finset.sum_congr rfl hLHS]
  obtain ⟨⟨wS, jS⟩, hS_eq⟩ := (tupleIdxEquiv hchk).surjective S
  have hS_def : tupleToPowerset hchk ⟨wS, jS⟩ = S := hS_eq
  have hwS : ∑ u ∈ S.1, u.1 = wS.1 := by rw [← hS_def]; exact weight_tupleToPowerset hchk ⟨wS, jS⟩
  by_cases hwm : wS.1 = w.1 + 1
  · have hlt : w.1 + 1 < r * d + 1 := hwm ▸ wS.2
    rw [dif_pos hlt]
    have hwEq : wS = ⟨w.1 + 1, hlt⟩ := Fin.ext hwm
    subst hwEq
    have hRHS : (((lieStep1Mat r d w.1).map φ).mulVec
        (extWeightEquiv K hchk ((Pi.basisFun K (Fin d)).exteriorPower r S) ⟨w.1 + 1, hlt⟩)) i =
        φ (lieStep1Entry (incTuples r d w.1)[i] (incTuples r d (w.1 + 1))[jS]) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, extWeightEquiv_basis]
      rw [Finset.sum_eq_single jS]
      · rw [if_pos hS_def, mul_one]; rfl
      · intro j' _ hj'
        rw [if_neg (fun h ↦ hj' <| by
          have := (tupleIdxEquiv hchk).injective (h.trans hS_def.symm)
          exact eq_of_heq (Sigma.ext_iff.mp this).2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ jS) h
    rw [hRHS]
    set Lout := (incTuples r d w.1)[i]; set Lin := (incTuples r d (w.1 + 1))[jS]
    have hLout_spec := (checkTuples_spec hchk).2.2 w Lout (List.getElem_mem i.2)
    have hLin_spec := (checkTuples_spec hchk).2.2 ⟨w.1 + 1, hlt⟩ Lin (List.getElem_mem jS.2)
    have hpred : ∀ (z : Fin d), z ∈ S.1 →
        (1 ≤ z.1 ∧ (⟨z.1 - 1, by omega⟩ : Fin d) ∉ S.1 ∧
          T.1 = insert ⟨z.1 - 1, by omega⟩ (S.1.erase z)) ↔
        (1 ≤ z.1 ∧ z.1 - 1 ∉ Lin ∧ Lout = Lin.map fun y ↦ if y = z.1 then z.1 - 1 else y) := by
      intro z hz
      have hnot_iff : (⟨z.1 - 1, by omega⟩ : Fin d) ∉ S.1 ↔ z.1 - 1 ∉ Lin := by
        rw [← hS_def, mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩]
      have hmap_pair : z.1 - 1 ∉ Lin → (Lin.map fun y ↦ if y = z.1 then z.1 - 1 else y).Pairwise (· < ·) := by
        intro hnot; rw [List.pairwise_map]
        refine hLin_spec.2.1.imp_of_mem fun {a b} ha hb hab ↦ ?_
        split_ifs with h1 h2
        · omega
        · omega
        · subst h2; have hne : a ≠ b - 1 := fun h ↦ hnot (h ▸ ha); omega
        · exact hab
      have hmem_map : ∀ hnot : z.1 - 1 ∉ Lin, ∀ y : ℕ,
          y ∈ (Lin.map fun u ↦ if u = z.1 then z.1 - 1 else u) ↔
            y = z.1 - 1 ∨ (y ≠ z.1 ∧ y ∈ Lin) := fun hnot y ↦ by
        rw [List.mem_map]; constructor
        · rintro ⟨u, hu, rfl⟩; split_ifs with h <;> [exact Or.inl rfl; exact Or.inr ⟨h, hu⟩]
        · rintro (rfl | ⟨hne, hy⟩)
          · exact ⟨z.1, by rw [← mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩, hS_def]; exact hz, by simp⟩
          · exact ⟨y, hy, if_neg hne⟩
      refine ⟨fun ⟨h1z, hnot, hTeq⟩ ↦ ⟨h1z, hnot_iff.mp hnot,
          pairwise_lt_eq_of_mem_iff hLout_spec.2.1 (hmap_pair (hnot_iff.mp hnot)) fun y ↦ ?_⟩,
        fun ⟨h1z, hnotL, hLeq⟩ ↦ ⟨h1z, hnot_iff.mpr hnotL, Finset.ext fun y ↦ ?_⟩⟩
      · rw [hmem_map (hnot_iff.mp hnot)]
        by_cases hyd : y < d
        · rw [← mem_tupleToPowerset_iff hchk ⟨w, i⟩ ⟨y, hyd⟩, show tupleToPowerset hchk ⟨w, i⟩ = T from rfl,
            hTeq, Finset.mem_insert, Finset.mem_erase, ← mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩ ⟨y, hyd⟩, hS_def]
          exact ⟨fun h ↦ h.elim (Or.inl ∘ congrArg Fin.val) (fun ⟨hne, hm⟩ ↦ Or.inr ⟨fun h ↦ hne (Fin.ext h), hm⟩),
            fun h ↦ h.elim (fun h ↦ Or.inl (Fin.ext h)) (fun ⟨hne, hm⟩ ↦ Or.inr ⟨fun h ↦ hne (congrArg Fin.val h), hm⟩)⟩
        · exact ⟨fun h ↦ absurd (hLout_spec.2.2.1 y h) hyd,
            fun h ↦ h.elim (fun h ↦ by omega) (fun ⟨_, hm⟩ ↦ absurd (hLin_spec.2.2.1 y hm) hyd)⟩
      · rw [show T = tupleToPowerset hchk ⟨w, i⟩ from rfl, mem_tupleToPowerset_iff hchk ⟨w, i⟩ y,
          hLeq, hmem_map hnotL, Finset.mem_insert, Finset.mem_erase, ← hS_def,
          mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩ y]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Fin.ext h)) (fun ⟨hne, hm⟩ ↦ Or.inr ⟨fun h ↦ hne (congrArg Fin.val h), hm⟩),
          fun h ↦ h.elim (Or.inl ∘ congrArg Fin.val) (fun ⟨hne, hm⟩ ↦ Or.inr ⟨fun h ↦ hne (Fin.ext h), hm⟩)⟩
    dsimp only [lieStep1Entry]
    by_cases hany : Lin.any (fun x ↦ decide (1 ≤ x ∧ x - 1 ∉ Lin ∧ Lout = Lin.map fun y ↦ if y = x then x - 1 else y)) = true
    · rw [if_pos hany, map_one]
      rcases List.any_eq_true.mp hany with ⟨x, hxL, hxs⟩
      have hx_d : x < d := hLin_spec.2.2.1 x hxL
      have hxS : (⟨x, hx_d⟩ : Fin d) ∈ S.1 := by
        rw [← hS_def, mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩]; exact hxL
      have hsat := (hpred ⟨x, hx_d⟩ hxS).mpr (of_decide_eq_true hxs)
      rw [Finset.sum_eq_single (⟨⟨x, hx_d⟩, hxS⟩ : {z // z ∈ S.1})]
      · rw [if_pos hsat]
      · intro z _ hz; refine if_neg fun hzsat ↦ hz (Subtype.ext ?_)
        by_contra hne
        have hznot : z.1 ∉ T.1 := by
          rw [hzsat.2.2]; simp only [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ h.1 rfl⟩
        exact hznot (hsat.2.2 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, z.2⟩))
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [if_neg hany, map_zero]
      refine Finset.sum_eq_zero fun z _ ↦ if_neg fun hzsat ↦ hany (List.any_eq_true.mpr ?_)
      exact ⟨z.1.1, by rw [← mem_tupleToPowerset_iff hchk ⟨⟨w.1 + 1, hlt⟩, jS⟩, hS_def]; exact z.2,
        decide_eq_true ((hpred z.1 z.2).mp hzsat)⟩
  · have hLHS0 : (∑ z ∈ S.1.attach,
        if 1 ≤ z.1.1 ∧ (⟨z.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 ∧
            T.1 = insert ⟨z.1.1 - 1, by omega⟩ (S.1.erase z.1) then (1 : K) else 0) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ if_neg fun h ↦ hwm <| by
        have hsum := Finset.add_sum_erase S.1 (fun u : Fin d ↦ u.1) z.2
        have hTw : ∑ u ∈ T.1, u.1 = (z.1.1 - 1) + ∑ u ∈ S.1.erase z.1, u.1 := by
          rw [h.2.2, Finset.sum_insert (fun hm ↦ h.2.1 (Finset.mem_of_mem_erase hm))]
        omega
    rw [hLHS0]; symm; split_ifs with hlt
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, extWeightEquiv_basis]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [if_neg (fun h ↦ hwm <| by
        have := weight_tupleToPowerset hchk ⟨⟨w.1 + 1, hlt⟩, j⟩; rw [h, hwS] at this; exact this), mul_zero]
    · rfl

/-! ### List-backed `m = 1` matrix chain & `TauCeti.rowReduce` rank transfer -/

private def dotL : List (ZMod 3) → List (ZMod 3) → ZMod 3
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

private lemma dotL_ofFn {k : ℕ} (f g : Fin k → ZMod 3) :
    dotL (List.ofFn f) (List.ofFn g) = ∑ i : Fin k, f i * g i := by
  induction k with
  | zero => simp [dotL]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, dotL, ih, Fin.sum_univ_succ]

private def getZ3 : List (ZMod 3) → ℕ → ZMod 3
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i + 1 => getZ3 as i

private lemma getZ3_ofFn {n : ℕ} (f : Fin n → ZMod 3) (j : Fin n) :
    getZ3 (List.ofFn f) j.1 = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases (by simp [List.ofFn_succ, getZ3]) (fun i ↦ ?_) j
    simp only [List.ofFn_succ, Fin.val_succ, getZ3]; exact ih (fun k ↦ f k.succ) i

private def rowMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 3)) : List (List (ZMod 3)) :=
  List.ofFn fun i ↦ List.ofFn fun j ↦ M i j

private def colMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 3)) : List (List (ZMod 3)) :=
  List.ofFn fun j ↦ List.ofFn fun i ↦ M i j

private def mulMatL (Arows Bcols : List (List (ZMod 3))) : List (List (ZMod 3)) :=
  Arows.map fun row ↦ Bcols.map fun col ↦ dotL row col

private lemma mulMatL_eq {m k n : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 3))
    (B : Matrix (Fin k) (Fin n) (ZMod 3)) :
    mulMatL (rowMat A) (colMat B) = rowMat (A * B) := by
  simp only [mulMatL, rowMat, colMat, List.map_ofFn]
  congr 1; funext i; congr 1; funext j; exact dotL_ofFn (A i) (fun l ↦ B l j)

private def rowVecs (L : List (List (ZMod 3))) (n : ℕ) : List (Fin n → ZMod 3) :=
  L.map fun row j ↦ getZ3 row j.1

private lemma rowVecs_rowMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 3)) :
    rowVecs (rowMat M) n = List.ofFn M := by
  simp only [rowVecs, rowMat, List.map_ofFn]
  congr 1; funext i; funext j; exact getZ3_ofFn (M i) j

private lemma finrank_range_map_mulVecLin [CharP K 3] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 3)) :
    finrank K (LinearMap.range (A.map (ZMod.castHom (dvd_refl 3) K)).mulVecLin) =
      (TauCeti.rowReduce (List.ofFn A)).length := by
  let φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  letI : Algebra (ZMod 3) K := φ.toAlgebra
  let mkE (k : ℕ) : (K ⊗[ZMod 3] (Fin k → ZMod 3)) ≃ₗ[K] (Fin k → K) :=
    (TensorProduct.piScalarRight (ZMod 3) K K (Fin k)).trans
      (LinearEquiv.piCongrRight fun _ ↦
        { toFun := fun z ↦ TensorProduct.rid (ZMod 3) K z, invFun := fun c ↦ c ⊗ₜ[ZMod 3] 1
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun c z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul a b => simp [smul_eq_mul, mul_assoc]
            | add x y hx hy => simp [map_add, hx, hy]
          left_inv := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul a b => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
            | add x y hx hy => simp [map_add, hx, hy]
          right_inv := fun c ↦ by simp })
  have he : ∀ z, mkE m ((A.mulVecLin.baseChange K) z) = (A.map φ).mulVecLin (mkE n z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      funext i; simp only [mkE, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      simp [Finset.mul_sum, Algebra.smul_def, mul_left_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  have hrm : LinearMap.range (A.map φ).mulVecLin =
      Submodule.map (mkE m).toLinearMap (LinearMap.range (A.mulVecLin.baseChange K)) := by
    rw [← LinearMap.range_comp, show (mkE m).toLinearMap.comp (A.mulVecLin.baseChange K) =
        (A.map φ).mulVecLin.comp (mkE n).toLinearMap from LinearMap.ext he,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (mkE n).surjective)]
  rw [hrm, LinearEquiv.finrank_map_eq, finrank_range_baseChange,
    show finrank (ZMod 3) (LinearMap.range A.mulVecLin) = A.rank from rfl,
    matrix_rank_eq_rowReduce_length]

private lemma finrank_range_gradedShift {N k : ℕ} {m : Fin N → ℕ}
    (T : Module.End K (∀ w : Fin N, Fin (m w) → K))
    (B : ∀ w : Fin N, (h : w.1 + k < N) → (Fin (m ⟨w.1 + k, h⟩) → K) →ₗ[K] (Fin (m w) → K))
    (hT : ∀ y w, T y w = if h : w.1 + k < N then B w h (y ⟨w.1 + k, h⟩) else 0) :
    finrank K (LinearMap.range T) =
      ∑ w : Fin N, if h : w.1 + k < N then finrank K (LinearMap.range (B w h)) else 0 := by
  let S : ∀ w : Fin N, Submodule K (Fin (m w) → K) :=
    fun w ↦ if h : w.1 + k < N then LinearMap.range (B w h) else ⊥
  have hrg : LinearMap.range T = Submodule.pi Set.univ S := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies, S]
    refine ⟨fun ⟨x, hx⟩ w ↦ by rw [← hx, hT]; split_ifs with h; exact ⟨_, rfl⟩; exact Submodule.zero_mem _,
      fun hy ↦ ?_⟩
    choose x hx using fun (w : Fin N) (h : w.1 + k < N) ↦ by have := hy w; rwa [dif_pos h] at this
    refine ⟨fun u ↦ if hu : k ≤ u.1 then x ⟨u.1 - k, by omega⟩ (by dsimp; omega) else 0, funext fun w ↦ ?_⟩
    rw [hT]; split_ifs with h
    · rw [dif_pos (by dsimp; omega : k ≤ (⟨w.1 + k, h⟩ : Fin N).1)]
      have harg : ∀ (w' : Fin N) (hw' : w' = w) (h' : w'.1 + k < N), B w h (x w' h') = y w := by
        rintro _ rfl _; exact hx w h
      exact harg _ (Fin.ext (by dsimp; omega)) _
    · have := hy w; rwa [dif_neg h, Submodule.mem_bot] at this
  let ePi : (Submodule.pi Set.univ S : Submodule K (∀ w : Fin N, Fin (m w) → K)) ≃ₗ[K]
      (∀ w : Fin N, S w) :=
    { toFun := fun v w ↦ ⟨v.1 w, v.2 w trivial⟩, invFun := fun f ↦ ⟨fun w ↦ (f w).1, fun w _ ↦ (f w).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hrg, ePi.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun w _ ↦ by dsimp [S]; split_ifs <;> [rfl; exact finrank_bot K _]

private def liePowMat (r d : ℕ) : (k w : ℕ) →
    Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d (w + k)).length) (ZMod 3)
  | 0, _ => 1
  | k + 1, w => liePowMat r d k w * lieStep1Mat r d (w + k)

private def liePowRows (r d : ℕ) : ℕ → ℕ → List (List (ZMod 3))
  | 0, w => rowMat (1 : Matrix (Fin (incTuples r d w).length) (Fin (incTuples r d w).length) (ZMod 3))
  | k + 1, w => mulMatL (liePowRows r d k w) (colMat (lieStep1Mat r d (w + k)))

private lemma liePowRows_eq (r d k w : ℕ) :
    liePowRows r d k w = rowMat (liePowMat r d k w) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [liePowRows, liePowMat]; rw [ih, mulMatL_eq]

private def gradedRankSum (r d k : ℕ) : ℕ :=
  ∑ w : Fin (r * d + 1),
    if w.1 + k < r * d + 1 then
      (TauCeti.rowReduce
        (rowVecs (liePowRows r d k w.1) (incTuples r d (w.1 + k)).length)).length
    else 0

private lemma rankSeq_lie_pow [CharP K 3] {r d : ℕ} (hchk : checkTuples r d = true) (k : ℕ) :
    rankSeq (1 + derivationExt r (shift K d)) k = gradedRankSum r d k := by
  set φ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hstep : ∀ x (w : Fin (r * d + 1)),
      extWeightEquiv K hchk ((derivationExt r (shift K d) ^ k) x) w =
        if h : w.1 + k < r * d + 1 then
          ((liePowMat r d k w.1).map φ).mulVec (extWeightEquiv K hchk x ⟨w.1 + k, h⟩)
        else 0 := by
    induction k with
    | zero =>
      intro x w; rw [pow_zero, Module.End.one_apply, dif_pos w.2]
      have h1 : (1 : Matrix (Fin (incTuples r d w.1).length) (Fin (incTuples r d w.1).length) (ZMod 3)).map φ = 1 := by
        ext i j; by_cases h : i = j <;> simp [h]
      dsimp only [liePowMat]; rw [h1, Matrix.one_mulVec]; rfl
    | succ k ih =>
      intro x w; rw [pow_succ, Module.End.mul_apply, ih]
      by_cases h1 : w.1 + (k + 1) < r * d + 1
      · have hk : w.1 + k < r * d + 1 := by omega
        rw [dif_pos h1, dif_pos hk, extWeightEquiv_derivationExt_shift hchk, dif_pos h1]
        have hmap : (liePowMat r d k w.1 * lieStep1Mat r d (w.1 + k)).map φ =
            (liePowMat r d k w.1).map φ * (lieStep1Mat r d (w.1 + k)).map φ := by
          ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
        dsimp only [liePowMat]; rw [hmap, Matrix.mulVec_mulVec]
      · rw [dif_neg h1]
        by_cases hk : w.1 + k < r * d + 1
        · rw [dif_pos hk, extWeightEquiv_derivationExt_shift hchk, dif_neg h1, Matrix.mulVec_zero]
        · rw [dif_neg hk]
  let E := extWeightEquiv K hchk
  let T : Module.End K (∀ w : Fin (r * d + 1), Fin (incTuples r d w.1).length → K) :=
    E.toLinearMap.comp ((derivationExt r (shift K d) ^ k).comp E.symm.toLinearMap)
  have hrg : LinearMap.range T =
      (LinearMap.range (derivationExt r (shift K d) ^ k)).map E.toLinearMap := by
    ext y; simp only [T, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨_, ⟨E.symm z, rfl⟩, hz⟩,
      fun ⟨_, ⟨z, rfl⟩, hy⟩ ↦ ⟨E z, by rwa [E.symm_apply_apply]⟩⟩
  rw [rankSeq, add_sub_cancel_left, ← E.finrank_map_eq, ← hrg,
    finrank_range_gradedShift T (fun w _ ↦ ((liePowMat r d k w.1).map φ).mulVecLin) (fun y w ↦ by
      change E ((derivationExt r (shift K d) ^ k) (E.symm y)) w = _
      rw [hstep (E.symm y) w, E.apply_symm_apply]; rfl), gradedRankSum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> [rw [finrank_range_map_mulVecLin, liePowRows_eq, rowVecs_rowMat]; rfl]

private lemma derivationExt_shift8_pow_nine [CharP K 3] (r : ℕ) :
    (derivationExt r (shift K 8)) ^ 9 = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h9 : (shift K 8) ^ 9 = 0 := LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [shift_pow_apply]; simp [show ¬ i.1 + 9 < 8 by omega]
  rw [show 9 = 3 * 3 by decide, pow_mul, derivationExt_pow_prime 3, derivationExt_pow_prime 3,
    ← pow_mul, h9]
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; simp [derivationExt_ιMulti]

private lemma blockCount_lie_J8_low [CharP K 3] (c : ℕ) :
    blockCount (1 + derivationExt 0 (shift K 8)) c = (if c = 1 then 1 else 0) ∧
    blockCount (1 + derivationExt 1 (shift K 8)) c = (if c = 8 then 1 else 0) ∧
    blockCount (1 + derivationExt 2 (shift K 8)) c =
      (if c = 1 then 1 else 0) + (if c = 9 then 3 else 0) ∧
    blockCount (1 + derivationExt 3 (shift K 8)) c =
      (if c = 1 then 2 else 0) + (if c = 9 then 6 else 0) ∧
    blockCount (1 + derivationExt 4 (shift K 8)) c =
      (if c = 8 then 2 else 0) + (if c = 9 then 6 else 0) := by
  have hpow9 : ∀ r, ((1 + derivationExt r (shift K 8)) - 1) ^ 9 = 0 := fun r ↦ by
    rw [add_sub_cancel_left]; exact derivationExt_shift8_pow_nine r
  have hbc_ge10 : ∀ r, 10 ≤ c → blockCount (1 + derivationExt r (shift K 8)) c = 0 :=
    fun r hc ↦ blockCount_eq_zero_of_sub_one_pow_eq_zero (hpow9 r) (by omega)
  have hr_eq : ∀ r j, rankSeq (1 + derivationExt r (shift K 8)) j =
      blockCount (1 + derivationExt r (shift K 8)) 1 * (1 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 2 * (2 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 3 * (3 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 4 * (4 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 5 * (5 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 6 * (6 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 7 * (7 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 8 * (8 - j) +
      blockCount (1 + derivationExt r (shift K 8)) 9 * (9 - j) := fun r j ↦ by
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero (hpow9 r) j,
      show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]; simp [add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hD0 : derivationExt 0 (shift K 8) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; simp [derivationExt_ιMulti]
    rw [hD0, add_zero, blockCount_one, exteriorPower.finrank_eq, Module.finrank_fin_fun]; simp
  · have h1eq : (1 : Module.End K (⋀[K]^1 (Fin 8 → K))) + derivationExt 1 (shift K 8) =
        extMap 1 (jordanBlock K 8) := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      change exteriorPower.ιMulti K 1 v + derivationExt 1 (shift K 8) (exteriorPower.ιMulti K 1 v) =
        extMap 1 (jordanBlock K 8) (exteriorPower.ιMulti K 1 v)
      rw [derivationExt_ιMulti, Fin.sum_univ_one, extMap, exteriorPower.map_apply_ιMulti,
        show jordanBlock K 8 ∘ v = Function.update v 0 (v 0 + shift K 8 (v 0)) from
          funext fun i ↦ by fin_cases i; simp [jordanBlock],
        (exteriorPower.ιMulti K 1).map_update_add,
        show Function.update v 0 (v 0) = v from funext fun i ↦ by fin_cases i; simp]
    rw [h1eq, blockCount_extMap_one, blockCount_jordanBlock K (by decide : 0 < 8) c]
  · have h0 := hr_eq 2 0; have h8 := hr_eq 2 8
    have hd : rankSeq (1 + derivationExt 2 (shift K 8)) 0 = 28 := by
      rw [rankSeq_zero, exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have hc8 : rankSeq (1 + derivationExt 2 (shift K 8)) 8 = 3 :=
      (rankSeq_lie_pow (K := K) (r := 2) (d := 8) (by decide) 8).trans (by decide)
    rw [hd] at h0; rw [hc8] at h8
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 2 hge]; split_ifs <;> omega
  · have h0 := hr_eq 3 0; have h1 := hr_eq 3 1; have h8 := hr_eq 3 8
    have hd : rankSeq (1 + derivationExt 3 (shift K 8)) 0 = 56 := by
      rw [rankSeq_zero, exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have hc1 : rankSeq (1 + derivationExt 3 (shift K 8)) 1 = 48 :=
      (rankSeq_lie_pow (K := K) (r := 3) (d := 8) (by decide) 1).trans (by decide)
    have hc8 : rankSeq (1 + derivationExt 3 (shift K 8)) 8 = 6 :=
      (rankSeq_lie_pow (K := K) (r := 3) (d := 8) (by decide) 8).trans (by decide)
    rw [hd] at h0; rw [hc1] at h1; rw [hc8] at h8
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 3 hge]; split_ifs <;> omega
  · have h0 := hr_eq 4 0; have h7 := hr_eq 4 7; have h8 := hr_eq 4 8
    have hd : rankSeq (1 + derivationExt 4 (shift K 8)) 0 = 70 := by
      rw [rankSeq_zero, exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
    have hc7 : rankSeq (1 + derivationExt 4 (shift K 8)) 7 = 14 :=
      (rankSeq_lie_pow (K := K) (r := 4) (d := 8) (by decide) 7).trans (by decide)
    have hc8 : rankSeq (1 + derivationExt 4 (shift K 8)) 8 = 6 :=
      (rankSeq_lie_pow (K := K) (r := 4) (d := 8) (by decide) 8).trans (by decide)
    rw [hd] at h0; rw [hc7] at h7; rw [hc8] at h8
    rcases lt_or_ge c 10 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; omega
    · rw [hbc_ge10 4 hge]; split_ifs <;> omega

/-! ### Explicit `U^7 ≠ 0` witness on `Λ^3(J_6)` in char `3` -/

private noncomputable def w3 {M : Type*} [AddCommGroup M] [Module K M] (x y z : M) : ⋀[K]^3 M :=
  exteriorPower.ιMulti K 3 ![x, y, z]

private lemma w3_add_left {M : Type*} [AddCommGroup M] [Module K M] (x₁ x₂ y z : M) :
    w3 (K := K) (x₁ + x₂) y z = w3 x₁ y z + w3 x₂ y z := by
  simpa [w3, show Function.update ![x₁, y, z] 0 (x₁ + x₂) = ![x₁ + x₂, y, z] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x₁, y, z] 0 x₁ = ![x₁, y, z] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x₁, y, z] 0 x₂ = ![x₂, y, z] from funext fun i ↦ by fin_cases i <;> rfl] using
    (exteriorPower.ιMulti K 3).map_update_add ![x₁, y, z] 0 x₁ x₂

private lemma w3_add_mid {M : Type*} [AddCommGroup M] [Module K M] (x y₁ y₂ z : M) :
    w3 (K := K) x (y₁ + y₂) z = w3 x y₁ z + w3 x y₂ z := by
  simpa [w3, show Function.update ![x, y₁, z] 1 (y₁ + y₂) = ![x, y₁ + y₂, z] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x, y₁, z] 1 y₁ = ![x, y₁, z] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x, y₁, z] 1 y₂ = ![x, y₂, z] from funext fun i ↦ by fin_cases i <;> rfl] using
    (exteriorPower.ιMulti K 3).map_update_add ![x, y₁, z] 1 y₁ y₂

private lemma w3_add_right {M : Type*} [AddCommGroup M] [Module K M] (x y z₁ z₂ : M) :
    w3 (K := K) x y (z₁ + z₂) = w3 x y z₁ + w3 x y z₂ := by
  simpa [w3, show Function.update ![x, y, z₁] 2 (z₁ + z₂) = ![x, y, z₁ + z₂] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x, y, z₁] 2 z₁ = ![x, y, z₁] from funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update ![x, y, z₁] 2 z₂ = ![x, y, z₂] from funext fun i ↦ by fin_cases i <;> rfl] using
    (exteriorPower.ιMulti K 3).map_update_add ![x, y, z₁] 2 z₁ z₂

private lemma rankSeq_extMap_3_J6_7_ge_one [CharP K 3] :
    1 ≤ rankSeq (extMap 3 (jordanBlock K 6)) 7 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b := Pi.basisFun K (Fin 6); let N := shift K 6
  let U := extMap 3 (jordanBlock K 6); let V : Module.End K (⋀[K]^3 (Fin 6 → K)) := U - 1
  have hN : ∀ i : Fin 6, N (b i) = if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0 := fun i ↦ by
    simpa [N, pow_one] using shift_pow_basis (K := K) (d := 6) (m := 1) i
  have hN3' : ∀ i : Fin 6, (N ^ 3) (b i) = if h : 3 ≤ i.1 then b ⟨i.1 - 3, by omega⟩ else 0 :=
    shift_pow_basis (K := K) (d := 6) (m := 3)
  have hN0 : N (b 0) = 0 := by simp [hN]
  have hN1 : N (b 1) = b 0 := by simp [hN]
  have hN2 : N (b 2) = b 1 := by simp [hN]
  have hN3 : N (b 3) = b 2 := by simp [hN]
  have hN4 : N (b 4) = b 3 := by simp [hN]
  have hN5 : N (b 5) = b 4 := by simp [hN]
  have h30 : (N ^ 3) (b 0) = 0 := by simp [hN3']
  have h31 : (N ^ 3) (b 1) = 0 := by simp [hN3']
  have h32 : (N ^ 3) (b 2) = 0 := by simp [hN3']
  have h33 : (N ^ 3) (b 3) = b 0 := by simp [hN3']
  have h34 : (N ^ 3) (b 4) = b 1 := by simp [hN3']
  have h35 : (N ^ 3) (b 5) = b 2 := by simp [hN3']
  have hext : ∀ (f : Module.End K (Fin 6 → K)) x y z, extMap 3 f (w3 x y z) = w3 (f x) (f y) (f z) :=
    fun f x y z ↦ by rw [w3, w3, extMap, exteriorPower.map_apply_ιMulti]; congr 1; funext i; fin_cases i <;> rfl
  have h01 : ∀ x z : Fin 6 → K, w3 x x z = 0 := fun x z ↦
    (exteriorPower.ιMulti K 3).map_eq_zero_of_eq ![x, x, z] (i := 0) (j := 1) rfl (by decide)
  have h02 : ∀ x y : Fin 6 → K, w3 x y x = 0 := fun x y ↦
    (exteriorPower.ιMulti K 3).map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide)
  have h12 : ∀ x y : Fin 6 → K, w3 x y y = 0 := fun x y ↦
    (exteriorPower.ιMulti K 3).map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)
  have hs01 : ∀ x y z : Fin 6 → K, w3 y x z = -w3 x y z := fun x y z ↦ by
    have h := (exteriorPower.ιMulti K 3).map_swap ![x, y, z] (by decide : (0 : Fin 3) ≠ 1)
    rwa [show ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] from funext fun i ↦ by fin_cases i <;> rfl] at h
  have hs12 : ∀ x y z : Fin 6 → K, w3 x z y = -w3 x y z := fun x y z ↦ by
    have h := (exteriorPower.ιMulti K 3).map_swap ![x, y, z] (by decide : (1 : Fin 3) ≠ 2)
    rwa [show ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] from funext fun i ↦ by fin_cases i <;> rfl] at h
  have hU3 : V ^ 3 = extMap 3 (1 + N ^ 3) - 1 := by
    have h1 := sub_one_pow_prime_pow (K := K) 3 (e := 1) U
    have h2 := sub_one_pow_prime_pow (K := K) 3 (e := 1) (jordanBlock K 6)
    rw [pow_one, extMap_pow] at h1; rw [pow_one, jordanBlock_sub_one] at h2
    rw [h1, eq_add_of_sub_eq' h2.symm]
  let T : Module.End K (⋀[K]^3 (Fin 6 → K)) := extMap 3 (1 + N ^ 3) - 1
  have hTa : ∀ x y z, T (w3 x y z) = w3 (x + (N ^ 3) x) (y + (N ^ 3) y) (z + (N ^ 3) z) - w3 x y z :=
    fun _ _ _ ↦ by simp only [T, LinearMap.sub_apply, Module.End.one_apply, hext, LinearMap.add_apply]
  have h3z : ∀ v : ⋀[K]^3 (Fin 6 → K), v + v + v = 0 := fun v ↦ by
    rw [show v + v + v = (3 : ℕ) • v by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul],
      ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K 3, zero_smul]
  have hU6 : (V ^ 6) (w3 (b 3) (b 4) (b 5)) =
      (2 : K) • (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) := by
    rw [show 6 = 3 + 3 by decide, pow_add, hU3, Module.End.mul_apply]
    change T (T (w3 (b 3) (b 4) (b 5))) = _
    have hT345 : T (w3 (b 3) (b 4) (b 5)) = w3 (b 3) (b 4) (b 2) + w3 (b 3) (b 1) (b 5) +
        w3 (b 3) (b 1) (b 2) + w3 (b 0) (b 4) (b 5) + w3 (b 0) (b 4) (b 2) +
        w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 1) (b 2) := by
      rw [hTa, h33, h34, h35]; simp only [w3_add_left, w3_add_mid, w3_add_right]; abel
    rw [hT345]; simp only [map_add, hTa, h30, h31, h32, h33, h34, h35, add_zero,
      w3_add_left, w3_add_mid, w3_add_right, two_smul]
    calc _ = (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) +
          (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 4) (b 2) + w3 (b 3) (b 1) (b 2)) +
          ((w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2)) +
           (w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2) + w3 (b 0) (b 1) (b 2))) := by abel
      _ = _ := by rw [h3z, add_zero, add_zero]
  have hVa : ∀ x y z, V (w3 x y z) = w3 (x + N x) (y + N y) (z + N z) - w3 x y z :=
    fun _ _ _ ↦ by simp only [V, U, LinearMap.sub_apply, Module.End.one_apply, hext, jordanBlock, LinearMap.add_apply, N]
  have hU7_ne : (V ^ 7) (w3 (b 3) (b 4) (b 5)) ≠ 0 := by
    rw [pow_succ', Module.End.mul_apply, hU6, map_smul, map_add, map_add, hVa, hVa, hVa,
      hN0, hN1, hN2, hN3, hN4, hN5]
    simp only [add_zero, w3_add_left, w3_add_mid, w3_add_right, h01, h02, h12, zero_add]
    rw [hs12 (b 0) (b 4) (b 1), hs01 (b 3) (b 0) (b 2), hs01 (b 3) (b 0) (b 1),
      hs01 (b 0) (b 2) (b 1), hs12 (b 0) (b 1) (b 2), neg_neg]
    have hsum : w3 (b 0) (b 1) (b 4) + (-w3 (b 0) (b 1) (b 4) + w3 (b 0) (b 3) (b 2) +
        w3 (b 0) (b 3) (b 1)) + (-w3 (b 0) (b 3) (b 2) + -w3 (b 0) (b 3) (b 1) +
        w3 (b 0) (b 1) (b 2)) = w3 (b 0) (b 1) (b 2) := by abel
    have hsub : (w3 (b 0) (b 1) (b 5) + w3 (b 0) (b 1) (b 4) - w3 (b 0) (b 1) (b 5)) +
        (w3 (b 0) (b 4) (b 2) + -w3 (b 0) (b 1) (b 4) + (w3 (b 0) (b 3) (b 2) + w3 (b 0) (b 3) (b 1)) - w3 (b 0) (b 4) (b 2)) +
        (w3 (b 3) (b 1) (b 2) + (-w3 (b 0) (b 3) (b 2) + -w3 (b 0) (b 3) (b 1)) + w3 (b 0) (b 1) (b 2) - w3 (b 3) (b 1) (b 2)) =
        w3 (b 0) (b 1) (b 2) := by abel
    rw [hsub]
    have h2ne : (2 : K) ≠ 0 := fun h0 ↦ absurd ((CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h0)) (by decide)
    refine smul_ne_zero h2ne ?_
    let S012 : Set.powersetCard (Fin 6) 3 := ⟨{0, 1, 2}, by decide⟩
    have hbas : (b.exteriorPower 3) S012 = w3 (b 0) (b 1) (b 2) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, w3]; congr 1; funext i
      have hord : Set.powersetCard.ofFinEmbEquiv.symm S012 = OrderEmbedding.ofStrictMono
          (fun j : Fin 3 ↦ (⟨j.1, by omega⟩ : Fin 6)) (fun _ _ h ↦ h) := by
        ext j; exact congrFun (Finset.orderEmbOfFin_unique (s := S012.1) S012.2
          (fun k ↦ by fin_cases k <;> decide) (fun _ _ h ↦ h)) j
      rw [Function.comp_apply, hord]; fin_cases i <;> rfl
    rw [← hbas]; exact (b.exteriorPower 3).ne_zero S012
  haveI : Nontrivial (LinearMap.range (V ^ 7)) :=
    ⟨⟨⟨_, ⟨w3 (b 3) (b 4) (b 5), rfl⟩⟩, 0, fun h ↦ hU7_ne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos (R := K) (M := LinearMap.range (V ^ 7))

end PrivateHelpers

public section

variable {K : Type*} [Field K]

/-- **Gysin offset arithmetic**: centered strings in Gysin sub `Λ^p(J_{d-1})` and quotient
`Λ^{p-1}(J_{d-1})` shift to offsets `+p` and `p - d`; at `(5, 12)` and `(3, 14)`, the quotient
offsets `-7` and `-11` are not divisible by `p`. -/
theorem gysin_offset_arithmetic (w m p d : ℤ) :
    (gradedOffset w m p (d - 1) = 0 → gradedOffset (w + p) m p d = p) ∧
    (gradedOffset w m (p - 1) (d - 1) = 0 → gradedOffset (w + (p - 1)) m p d = p - d) ∧
    ¬ ((5 : ℤ) ∣ (5 - 12 : ℤ)) ∧
    ¬ ((3 : ℤ) ∣ (3 - 14 : ℤ)) := by
  refine ⟨fun hsub ↦ ?_, fun hquot ↦ ?_, by decide, by decide⟩
  · dsimp [gradedOffset] at hsub ⊢; linarith
  · dsimp [gradedOffset] at hquot ⊢; linarith

/-- Weight `∑ i ∈ S, i` of a basis subset `S` of `⋀^a (Fin d → K)`. -/
@[expose] def extWeight {d a : ℕ} (S : Set.powersetCard (Fin d) a) : ℕ :=
  ∑ i ∈ S.1, i.1

/-- The weight-`w` homogeneous subspace of `⋀[K]^a (Fin d → K)`. -/
@[expose] noncomputable def extWeightSubspace (K : Type*) [Field K] (a d w : ℕ) :
    Submodule K (⋀[K]^a (Fin d → K)) :=
  Submodule.span K
    ((fun S ↦ (Pi.basisFun K (Fin d)).exteriorPower a S) ''
      {S : Set.powersetCard (Fin d) a | extWeight S = w})

/-- Subset obtained from `S` by replacing `x ∈ S` with `x - m ∉ S` (`1 ≤ m ≤ x`). -/
@[expose] def shiftPowSubset {d a m : ℕ} (_ : 1 ≤ m) (S : Set.powersetCard (Fin d) a) (x : Fin d)
    (hx : x ∈ S.1) (hmx : m ≤ x.1) (hnot : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1) :
    Set.powersetCard (Fin d) a :=
  ⟨insert ⟨x.1 - m, by omega⟩ (S.1.erase x), by
    rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx, S.2]
    have hpos : 1 ≤ S.1.card := Finset.one_le_card.mpr ⟨x, hx⟩
    rw [S.2] at hpos; omega⟩

lemma extWeight_shiftPowSubset {d a m : ℕ} (hm : 1 ≤ m) (S : Set.powersetCard (Fin d) a)
    (x : Fin d) (hx : x ∈ S.1) (hmx : m ≤ x.1)
    (hnot : (⟨x.1 - m, by omega⟩ : Fin d) ∉ S.1) :
    extWeight (shiftPowSubset hm S x hx hmx hnot) + m = extWeight S := by
  dsimp [extWeight, shiftPowSubset]
  rw [Finset.sum_insert (fun h ↦ hnot (Finset.mem_of_mem_erase h))]
  have hsum := Finset.add_sum_erase S.1 (fun i : Fin d ↦ i.1) hx
  dsimp at hsum ⊢; omega

/-- Action of `derivationExt a (shift K d)` on the standard exterior basis. -/
theorem derivationExt_shift_basis {d a : ℕ} (S : Set.powersetCard (Fin d) a) :
    derivationExt a (shift K d) ((Pi.basisFun K (Fin d)).exteriorPower a S) =
      ∑ x ∈ S.1.attach,
        if h : 1 ≤ x.1.1 ∧ (⟨x.1.1 - 1, by omega⟩ : Fin d) ∉ S.1 then
          (Pi.basisFun K (Fin d)).exteriorPower a (shiftPowSubset le_rfl S x.1 x.2 h.1 h.2)
        else 0 :=
  derivationExt_shift_basis_priv S

/-- `derivationExt a (shift K d)` lowers weight by `1`. -/
theorem derivationExt_shift_mem_weightSubspace {a d w : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hv : v ∈ extWeightSubspace K a d (w + 1)) :
    derivationExt a (shift K d) v ∈ extWeightSubspace K a d w := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
  rintro _ ⟨S, hSw, rfl⟩; rw [derivationExt_shift_basis]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  split_ifs with hx
  · refine Submodule.subset_span ⟨shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2, ?_, rfl⟩
    have hw := extWeight_shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2
    change extWeight S = w + 1 at hSw; change extWeight _ = w; omega
  · exact Submodule.zero_mem _

/-- `derivationExt a (shift K d)` annihilates the weight-`0` subspace. -/
theorem derivationExt_shift_weightZero {a d : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hv : v ∈ extWeightSubspace K a d 0) :
    derivationExt a (shift K d) v = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hv
  rintro _ ⟨S, hSw, rfl⟩; rw [derivationExt_shift_basis]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hx
  · exfalso; have hw := extWeight_shiftPowSubset le_rfl S x.1 x.2 hx.1 hx.2
    change extWeight S = 0 at hSw; omega
  · rfl

/-- **Module-level link to `gradedOffset`**: if `v ∈ extWeightSubspace K a d wTop` satisfies
`D^(m - 1) v ≠ 0`, then `D^(m - 1) v` sits in weight `wBot = wTop - (m - 1)` and
`wBot + wTop - a(d - 1) = gradedOffset wBot m a d`. -/
theorem graded_string_top_bottom_weight {a d wTop m : ℕ} {v : ⋀[K]^a (Fin d → K)}
    (hm : 1 ≤ m) (hv : v ∈ extWeightSubspace K a d wTop)
    (hne : (derivationExt a (shift K d) ^ (m - 1)) v ≠ 0) :
    m - 1 ≤ wTop ∧
      (derivationExt a (shift K d) ^ (m - 1)) v ∈ extWeightSubspace K a d (wTop - (m - 1)) ∧
      ((wTop - (m - 1) : ℕ) : ℤ) + (wTop : ℤ) - (a : ℤ) * ((d : ℤ) - 1) =
        gradedOffset ((wTop - (m - 1) : ℕ) : ℤ) (m : ℤ) (a : ℤ) (d : ℤ) := by
  have hpow : ∀ k w (u : ⋀[K]^a (Fin d → K)), u ∈ extWeightSubspace K a d w →
      (derivationExt a (shift K d) ^ k) u ≠ 0 →
      k ≤ w ∧ (derivationExt a (shift K d) ^ k) u ∈ extWeightSubspace K a d (w - k) := by
    intro k; induction k with
    | zero => intro w u hu _; exact ⟨Nat.zero_le w, by simpa using hu⟩
    | succ k ih =>
      intro w u hu hne'; rw [pow_succ, Module.End.mul_apply] at hne'
      rcases w with _ | w
      · exact absurd (by rw [derivationExt_shift_weightZero hu, map_zero]) hne'
      · obtain ⟨hle, hmem⟩ := ih w _ (derivationExt_shift_mem_weightSubspace hu) hne'
        exact ⟨by omega, by rw [pow_succ, Module.End.mul_apply, Nat.succ_sub_succ]; exact hmem⟩
  obtain ⟨hle, hmem⟩ := hpow (m - 1) wTop v hv hne
  refine ⟨hle, hmem, ?_⟩
  dsimp [gradedOffset]
  have h1 : ((wTop - (m - 1) : ℕ) : ℤ) = (wTop : ℤ) - ((m - 1 : ℕ) : ℤ) := Int.ofNat_sub hle
  have h2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
  linarith

/-- The even exterior power Lie action `1 + D` on `ExtEven K (Fin d → K)`. -/
@[expose] noncomputable def oneAddDerivationExtEven (K : Type*) [Field K] (d : ℕ) :
    Module.End K (ExtEven K (Fin d → K)) :=
  LinearMap.piMap fun r ↦ 1 + derivationExt r.1.1 (shift K d)

/-- The odd exterior power Lie action `1 + D` on `ExtOdd K (Fin d → K)`. -/
@[expose] noncomputable def oneAddDerivationExtOdd (K : Type*) [Field K] (d : ℕ) :
    Module.End K (ExtOdd K (Fin d → K)) :=
  LinearMap.piMap fun r ↦ 1 + derivationExt r.1.1 (shift K d)

/-- **Barrier B-A (`P(6)` failure in char `3`)**: on `Λ^3(K^6)` over any field `K` of char `3`,
`D = derivationExt 3 (shift K 6)` has Jordan type `2 J_7 ⊕ J_6` (violating `HasParity 3 (1 + D) 0`),
while the group-like action `U = extMap 3 (jordanBlock K 6)` has `1 ≤ rankSeq U 7`. -/
theorem barrier_BA_lie_fails_char3 [CharP K 3] :
    let D := derivationExt 3 (shift K 6)
    let U := extMap 3 (jordanBlock K 6)
    D ^ 7 = 0 ∧
    rankSeq (1 + D) 7 = 0 ∧
    blockCount (1 + D) 7 = 2 ∧
    blockCount (1 + D) 6 = 1 ∧
    (∀ c, c ≠ 6 → c ≠ 7 → blockCount (1 + D) c = 0) ∧
    ¬ HasParity 3 (1 + D) 0 ∧
    1 ≤ rankSeq U 7 ∧
    ∃ c, blockCount U c ≠ blockCount (1 + D) c := by
  let D := derivationExt 3 (shift K 6); let U := extMap 3 (jordanBlock K 6)
  have hr7 : rankSeq (1 + D) 7 = 0 :=
    (rankSeq_lie_pow (K := K) (r := 3) (d := 6) (by decide) 7).trans (by decide)
  have hr6 : rankSeq (1 + D) 6 = 2 :=
    (rankSeq_lie_pow (K := K) (r := 3) (d := 6) (by decide) 6).trans (by decide)
  have hr5 : rankSeq (1 + D) 5 = 5 :=
    (rankSeq_lie_pow (K := K) (r := 3) (d := 6) (by decide) 5).trans (by decide)
  have hD7 : D ^ 7 = 0 := by
    have hbot : LinearMap.range (D ^ 7) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by simpa [rankSeq] using hr7)
    exact LinearMap.ext fun x ↦ Submodule.mem_bot.mp (hbot ▸ LinearMap.mem_range_self _ x)
  have hpow7 : ((1 + D) - 1) ^ 7 = 0 := by rw [add_sub_cancel_left]; exact hD7
  have hIcc7 : ∀ j, rankSeq (1 + D) j =
      blockCount (1 + D) 1 * (1 - j) + blockCount (1 + D) 2 * (2 - j) +
      blockCount (1 + D) 3 * (3 - j) + blockCount (1 + D) 4 * (4 - j) +
      blockCount (1 + D) 5 * (5 - j) + blockCount (1 + D) 6 * (6 - j) +
      blockCount (1 + D) 7 * (7 - j) := fun j ↦ by
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow7 j,
      show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]; simp [add_assoc]
  have h0 := hIcc7 0; have h5 := hIcc7 5; have h6 := hIcc7 6
  have hdim : rankSeq (1 + D) 0 = 20 := by
    rw [rankSeq_zero, exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
  rw [hdim] at h0; rw [hr5] at h5; rw [hr6] at h6
  have hbc7 : blockCount (1 + D) 7 = 2 := by omega
  have hbc6 : blockCount (1 + D) 6 = 1 := by omega
  have hbc_other : ∀ c, c ≠ 6 → c ≠ 7 → blockCount (1 + D) c = 0 := fun c hc6 hc7 ↦ by
    rcases lt_or_ge c 8 with hlt | hge
    · interval_cases c
      · simp [blockCount]
      all_goals omega
    · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hpow7 (by omega)
  have hnot_par : ¬ HasParity 3 (1 + D) 0 := fun hpar ↦
    absurd (hpar 7 (by decide) (by omega)) (by decide)
  have hrank7_U : 1 ≤ rankSeq U 7 := rankSeq_extMap_3_J6_7_ge_one
  have hbc_ne : ∃ c, blockCount U c ≠ blockCount (1 + D) c := by
    by_contra hall; push Not at hall
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq
      (isUnipotent_extMap (isUnipotent_jordanBlock K 6) 3) ⟨7, hpow7⟩ hall
    have hr := rankSeq_conj U (1 + D) e he 7; omega
  exact ⟨hD7, hr7, hbc7, hbc6, hbc_other, hnot_par, hrank7_U, hbc_ne⟩

/-- **Barrier B-A (`S⁺ ≅ S⁻` on `J_8` in char `3`)**: under the primitive Lie action on `J_8`,
`ExtEven` and `ExtOdd` both have Jordan type `4 J_1 ⊕ 2 J_8 ⊕ 12 J_9` and are `K[D]`-isomorphic. -/
theorem barrier_BA_lie_halfSpin_equal_J8_char3 [CharP K 3] :
    (∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      blockCount (oneAddDerivationExtOdd K 8) c) ∧
    (∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0)) ∧
    ∃ e : ExtEven K (Fin 8 → K) ≃ₗ[K] ExtOdd K (Fin 8 → K),
      ∀ x, e (oneAddDerivationExtEven K 8 x) = oneAddDerivationExtOdd K 8 (e x) := by
  have hev : ∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0) := fun c ↦ by
    rw [oneAddDerivationExtEven, blockCount_piMap]
    have hsum : ∑ r : {r : Fin (finrank K (Fin 8 → K) + 1) // Even r.1},
        blockCount (1 + derivationExt r.1.1 (shift K 8)) c =
        ∑ r ∈ ({0, 2, 4, 6, 8} : Finset ℕ), blockCount (1 + derivationExt r (shift K 8)) c :=
      Finset.sum_bij (fun r _ ↦ r.1.1)
        (fun ⟨⟨v, hv⟩, ⟨k, hk⟩⟩ _ ↦ by
          rw [Module.finrank_fin_fun] at hv; dsimp at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
        (fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact ⟨⟨⟨0, by rw [Module.finrank_fin_fun]; omega⟩, ⟨0, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨2, by rw [Module.finrank_fin_fun]; omega⟩, ⟨1, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨4, by rw [Module.finrank_fin_fun]; omega⟩, ⟨2, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨6, by rw [Module.finrank_fin_fun]; omega⟩, ⟨3, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨8, by rw [Module.finrank_fin_fun]; omega⟩, ⟨4, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [blockCount_one_add_derivationExt_sub (d := 8) (r := 6) (by omega) c,
      blockCount_one_add_derivationExt_sub (d := 8) (r := 8) (by omega) c]
    obtain ⟨b0, _, b2, _, b4⟩ := blockCount_lie_J8_low (K := K) c
    rw [b0, b2, b4]; split_ifs <;> omega
  have hodd : ∀ c, blockCount (oneAddDerivationExtOdd K 8) c =
      (if c = 1 then 4 else 0) + (if c = 8 then 2 else 0) + (if c = 9 then 12 else 0) := fun c ↦ by
    rw [oneAddDerivationExtOdd, blockCount_piMap]
    have hsum : ∑ r : {r : Fin (finrank K (Fin 8 → K) + 1) // Odd r.1},
        blockCount (1 + derivationExt r.1.1 (shift K 8)) c =
        ∑ r ∈ ({1, 3, 5, 7} : Finset ℕ), blockCount (1 + derivationExt r (shift K 8)) c :=
      Finset.sum_bij (fun r _ ↦ r.1.1)
        (fun ⟨⟨v, hv⟩, ⟨k, hk⟩⟩ _ ↦ by
          rw [Module.finrank_fin_fun] at hv; dsimp at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
        (fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨⟨⟨1, by rw [Module.finrank_fin_fun]; omega⟩, ⟨0, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨3, by rw [Module.finrank_fin_fun]; omega⟩, ⟨1, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨5, by rw [Module.finrank_fin_fun]; omega⟩, ⟨2, rfl⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨⟨7, by rw [Module.finrank_fin_fun]; omega⟩, ⟨3, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [blockCount_one_add_derivationExt_sub (d := 8) (r := 5) (by omega) c,
      blockCount_one_add_derivationExt_sub (d := 8) (r := 7) (by omega) c]
    obtain ⟨_, b1, _, b3, _⟩ := blockCount_lie_J8_low (K := K) c
    rw [b1, b3]; split_ifs <;> omega
  have heq : ∀ c, blockCount (oneAddDerivationExtEven K 8) c =
      blockCount (oneAddDerivationExtOdd K 8) c := fun c ↦ by rw [hev c, hodd c]
  have hunip_ev : IsUnipotent (oneAddDerivationExtEven K 8) :=
    isUnipotent_piMap fun r ↦ ⟨9, by rw [add_sub_cancel_left]; exact derivationExt_shift8_pow_nine r.1.1⟩
  have hunip_odd : IsUnipotent (oneAddDerivationExtOdd K 8) :=
    isUnipotent_piMap fun r ↦ ⟨9, by rw [add_sub_cancel_left]; exact derivationExt_shift8_pow_nine r.1.1⟩
  exact ⟨heq, hev, exists_linearEquiv_of_blockCount_eq hunip_ev hunip_odd heq⟩

end

end OddPBarriers
