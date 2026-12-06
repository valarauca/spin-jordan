module

public import JordanCore.Exterior
public import JordanCore.Layers
import JordanCore.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.style.header false

/-! # OddPJordan.Research.ConnectingMap
Connecting-map lifting criterion for regular Jordan blocks (`n1_contra_prop81_connecting_map`)
and truncated-exponential `P`-action on `⋀^r(J_{s+b})` for `b < p`
(`n1_extend_r2_lemma32_exp_action`). -/

namespace OddPJordan

open Module JordanCore

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma ιMulti_eq_zero_of_card_gt_finrank_range {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (r : ℕ) {E : Module.End K V} (v : Fin r → V)
    (S : Finset (Fin r)) (hS : finrank K (LinearMap.range E) < S.card) :
    exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) = 0 := by
  classical
  let w : Fin r → V := fun i ↦ if i ∈ S then E (v i) else v i
  have hnotlin : ¬ LinearIndependent K (fun i : S ↦ (⟨E (v i.1), ⟨v i.1, rfl⟩⟩ : LinearMap.range E)) := fun hli ↦ by
    have := hli.fintype_card_le_finrank; rw [Fintype.card_coe] at this; omega
  obtain ⟨c, hcsum, ⟨i₀, hi₀⟩⟩ := Fintype.not_linearIndependent_iff.mp hnotlin
  have hw_sum : ∑ i : S, c i • w i.1 = 0 := by
    have hval := congrArg Subtype.val hcsum
    simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    convert hval using 2 with i; simp [w, i.2]
  have hwi₀ : w i₀.1 = ∑ i ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c i) • w i.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hw_sum
    have h2 := congrArg ((c i₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hw_sum)
    rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
    rw [h2]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, neg_mul, neg_smul]
  have hupd : w = Function.update w i₀.1 (∑ i ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c i) • w i.1) :=
    funext fun j ↦ by by_cases hji : j = i₀.1 <;> [(subst hji; rw [Function.update_self, hwi₀]); rw [Function.update_of_ne hji]]
  change exteriorPower.ιMulti K r w = 0
  rw [hupd, (exteriorPower.ιMulti K r).map_update_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(exteriorPower.ιMulti K r).map_update_smul]
  have hne : i.1 ≠ i₀.1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Subtype.ext h)
  rw [(exteriorPower.ιMulti K r).map_eq_zero_of_eq _ (by rw [Function.update_self, Function.update_of_ne hne]) hne.symm, smul_zero]

private lemma extMap_wedge_hom {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (r s : ℕ) (a : ⋀[K]^r V) (b : ⋀[K]^s V) :
    exteriorPower.wedge K W r s (exteriorPower.map r f a) (exteriorPower.map s f b) =
      exteriorPower.map (r + s) f (exteriorPower.wedge K V r s a b) := by
  have heq : (exteriorPower.wedge K W r s).compl₁₂ (exteriorPower.map r f) (exteriorPower.map s f) =
      (exteriorPower.wedge K V r s).compr₂ (exteriorPower.map (r + s) f) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₁
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₂
    change exteriorPower.wedge K W r s (exteriorPower.map r f (exteriorPower.ιMulti K r f₁))
        (exteriorPower.map s f (exteriorPower.ιMulti K s f₂)) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti,
      exteriorPower.wedge_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  exact LinearMap.congr_fun (LinearMap.congr_fun heq a) b

private lemma extWedge_cons_comm {V : Type*} [AddCommGroup V] [Module K V] (e : V) (r s : ℕ)
    (a : ⋀[K]^r V) (b : ⋀[K]^s V) :
    let eW (k : ℕ) : (⋀[K]^k V) →ₗ[K] (⋀[K]^(k + 1) V) :=
      (extCastEquiv (Nat.add_comm 1 k)).toLinearMap.comp ((exteriorPower.wedge K V 1 k) (exteriorPower.ιMulti K 1 fun _ ↦ e))
    exteriorPower.wedge K V r (s + 1) a (eW s b) =
      ((-1 : K) ^ r) • (extCastEquiv (by omega : (r + s) + 1 = r + (s + 1))).toLinearMap
        (eW (r + s) (exteriorPower.wedge K V r s a b)) := by
  dsimp only
  let eW (k : ℕ) : (⋀[K]^k V) →ₗ[K] (⋀[K]^(k + 1) V) :=
    (extCastEquiv (Nat.add_comm 1 k)).toLinearMap.comp ((exteriorPower.wedge K V 1 k) (exteriorPower.ιMulti K 1 fun _ ↦ e))
  have heW_ι : ∀ k (f : Fin k → V), eW k (exteriorPower.ιMulti K k f) = exteriorPower.ιMulti K (k + 1) (Fin.cons e f) := fun k f ↦ by
    simp only [eW, LinearMap.comp_apply, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe, extCastEquiv_ιMulti]
    congr 1; funext i; refine Fin.cases (by change Fin.append (fun _ : Fin 1 ↦ e) f (Fin.castAdd k 0) = e; simp [Fin.append_left]) (fun j ↦ ?_) i
    change Fin.append (fun _ : Fin 1 ↦ e) f (Fin.cast (Nat.add_comm 1 k).symm j.succ) = f j
    rw [show Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j from Fin.ext (by simp; omega), Fin.append_right]
  have heq : (exteriorPower.wedge K V r (s + 1)).compl₁₂ LinearMap.id (eW s) =
      (exteriorPower.wedge K V r s).compr₂ ((((-1 : K) ^ r) • (extCastEquiv (by omega : (r + s) + 1 = r + (s + 1))).toLinearMap).comp (eW (r + s))) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₁
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₂
    change exteriorPower.wedge K V r (s + 1) (exteriorPower.ιMulti K r f₁) (eW s (exteriorPower.ιMulti K s f₂)) = _
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
    rw [heW_ι, exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti, heW_ι, extCastEquiv_ιMulti]
    let σ : Equiv.Perm (Fin (r + (s + 1))) := finShiftCycle 0 r (by omega)
    have hcomp : (Fin.cons e (Fin.append f₁ f₂) ∘ Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm) ∘ σ =
        Fin.append f₁ (Fin.cons e f₂) := funext fun t ↦ by
      simp only [Function.comp_apply]; have hσ := finShiftCycle_apply 0 r (by omega) t
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add] at hσ
      by_cases h1 : t.1 < r
      · have hst : (σ t).1 = t.1 + 1 := by simpa [h1] using hσ
        rw [show Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) = (Fin.castAdd s ⟨t.1, h1⟩).succ from Fin.ext (by simp [hst]),
          Fin.cons_succ, Fin.append_left, show t = Fin.castAdd (s + 1) ⟨t.1, h1⟩ from Fin.ext rfl, Fin.append_left]
      · by_cases h2 : t.1 = r
        · have hst : (σ t).1 = 0 := by simpa [h1, h2] using hσ
          rw [show Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) = 0 from Fin.ext (by simp [hst]),
            Fin.cons_zero, show t = Fin.natAdd r (0 : Fin (s + 1)) from Fin.ext (by simp [h2]), Fin.append_right, Fin.cons_zero]
        · have hst : (σ t).1 = t.1 := by simpa [h1, h2] using hσ
          rw [show Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) = (Fin.natAdd r ⟨t.1 - r - 1, by omega⟩).succ from Fin.ext (by simp [hst]; omega),
            Fin.cons_succ, Fin.append_right, show t = Fin.natAdd r (⟨t.1 - r - 1, by omega⟩ : Fin s).succ from Fin.ext (by simp; omega), Fin.append_right, Fin.cons_succ]
    have hperm := (exteriorPower.ιMulti K (r + (s + 1))).map_perm
      (Fin.cons e (Fin.append f₁ f₂) ∘ Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm) σ
    rw [hcomp, Units.smul_def, finShiftCycle_sign 0 r (by omega), ← Int.cast_smul_eq_zsmul K] at hperm
    simpa using hperm
  exact LinearMap.congr_fun (LinearMap.congr_fun heq a) b

private lemma blockCount_bottomLayerMap_of_eq_ker_range {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {D₁ D₂ x : Module.End K M} (h1 : Commute D₁ x) (h2 : Commute D₂ x)
    (hker : ∀ n, LinearMap.ker (D₁ ^ n) = LinearMap.ker (D₂ ^ n))
    (hrange : ∀ n, LinearMap.range (D₁ ^ n) = LinearMap.range (D₂ ^ n)) (c m : ℕ) :
    blockCount (bottomLayerMap D₁ x h1 c) m = blockCount (bottomLayerMap D₂ x h2 c) m := by
  have hker1 : LinearMap.ker D₁ = LinearMap.ker D₂ := by simpa using hker 1
  let eTop : layerNum D₁ c ≃ₗ[K] layerNum D₂ c := LinearEquiv.ofEq _ _ (by simp only [layerNum, hker1, hrange])
  let eLayer : BottomLayer D₁ c ≃ₗ[K] BottomLayer D₂ c :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ _ ((layerDen D₂ c).mkQ.comp eTop.toLinearMap) fun z hz ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; simpa [layerDen, eTop, hker1, hrange] using hz)
      (Submodule.liftQ _ ((layerDen D₁ c).mkQ.comp eTop.symm.toLinearMap) fun z hz ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; simpa [layerDen, eTop, hker1, hrange] using hz)
      (by apply Submodule.linearMap_qext; ext z; change Submodule.Quotient.mk (eTop (eTop.symm z)) = _; rw [eTop.apply_symm_apply])
      (by apply Submodule.linearMap_qext; ext z; change Submodule.Quotient.mk (eTop.symm (eTop z)) = _; rw [eTop.symm_apply_apply])
  exact blockCount_conj _ _ eLayer (fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      rw [bottomLayerMap_mkQ]
      change Submodule.Quotient.mk (eTop ⟨x y.1, _⟩) = bottomLayerMap D₂ x h2 c (Submodule.Quotient.mk (eTop y))
      rw [bottomLayerMap_mkQ]; congr 1; exact Subtype.ext rfl) m

private lemma one_le_blockCount_extMap_one_of_wedge_ne {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} (hu : IsUnipotent u) {r t : ℕ}
    (hrt : r + t = finrank K V) (x : ⋀[K]^r V) (vtilde : ⋀[K]^t V)
    (hx : extMap r u x = x) (hvt : extMap t u vtilde = vtilde)
    (hwedge_ne : exteriorPower.wedge K V r t x vtilde ≠ 0) : 1 ≤ blockCount (extMap r u) 1 := by
  have hdet1 : extMap (r + t) u = 1 := LinearMap.ext fun z ↦ by
    have hz := extCastEquiv_extMap u hrt.symm ((extCastEquiv hrt.symm).symm z)
    rw [extMap_finrank_eq_one hu, Module.End.one_apply, LinearEquiv.apply_symm_apply] at hz; exact hz.symm
  have hnot_im : x ∉ LinearMap.range (extMap r u - 1) := fun ⟨y, hy⟩ ↦ hwedge_ne <| by
    rw [← hy, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply]
    have huw := extMap_wedge u r t y vtilde; rw [hdet1, Module.End.one_apply, hvt] at huw; rw [← huw, sub_self]
  have hlt : finrank K (↥(LinearMap.ker (extMap r u - 1) ⊓ LinearMap.range (extMap r u - 1))) < finrank K (↥(LinearMap.ker (extMap r u - 1))) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦
      hnot_im ((heq ▸ (by rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hx, sub_self] : x ∈ LinearMap.ker (extMap r u - 1))).2))
  have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range (extMap r u) 0
  have h2 := rankSeq_sub_succ_eq_finrank_ker_inf_range (extMap r u) 1
  simp only [pow_zero, LinearMap.range_one, inf_top_eq, pow_one] at h1 h2
  rw [blockCount, h1, h2]; omega

end PrivateHelpers

public section

variable {K : Type*} [Field K]

/-- **Proposition 8.1 (Connecting-map lifting criterion for `J_d`)**:
1. `Λ^d(L') = 0` (`L' = K^{d-1}` is isotropic for the top wedge pairing).
2. An invariant `v ∈ ker (extMap s u' - 1)` lifts to `ṽ ∈ ker (extMap (s+1) u - 1)` with
   `extContract φ s ṽ = ι(v)` iff `g ∧ v ∈ im (extMap (s+1) u' - 1)`.
3. If such a lifting invariant `v` pairs nontrivially with `x ∈ (Λ^r L')^G` (`r + s = d - 1`),
   then `1 ≤ blockCount (extMap r u) 1`. -/
theorem n1_contra_prop81_connecting_map {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    let u := jordanBlock K d
    let φ : (Fin d → K) →ₗ[K] K := LinearMap.proj (⟨d - 1, by omega⟩ : Fin d)
    let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
      { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
        map_add' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.1 < d - 1 <;> simp [h]
        map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.1 < d - 1 <;> simp [h] }
    let u' := jordanBlock K (d - 1)
    let g : Fin (d - 1) → K := Pi.single ⟨d - 2, by omega⟩ 1
    let gWedge (v : ⋀[K]^s (Fin (d - 1) → K)) : ⋀[K]^(s + 1) (Fin (d - 1) → K) :=
      (extCastEquiv (Nat.add_comm 1 s)).toLinearMap
        (exteriorPower.wedge K (Fin (d - 1) → K) 1 s (exteriorPower.ιMulti K 1 fun _ ↦ g) v)
    (∀ x y : ⋀[K]^d (Fin (d - 1) → K), x = y) ∧
    (∀ v : ⋀[K]^s (Fin (d - 1) → K), (extMap s u' - 1) v = 0 →
      ((∃ vtilde : ⋀[K]^(s + 1) (Fin d → K), (extMap (s + 1) u - 1) vtilde = 0 ∧ extContract φ s vtilde = exteriorPower.map s incl v) ↔
        gWedge v ∈ LinearMap.range (extMap (s + 1) u' - 1))) ∧
    (∀ (r : ℕ) (hrs : r + s = d - 1) (v : ⋀[K]^s (Fin (d - 1) → K)) (x : ⋀[K]^r (Fin (d - 1) → K)),
      (extMap s u' - 1) v = 0 → (extMap r u' - 1) x = 0 →
      gWedge v ∈ LinearMap.range (extMap (s + 1) u' - 1) →
      exteriorPower.wedge K (Fin (d - 1) → K) r s x v ≠ 0 → 1 ≤ blockCount (extMap r u) 1) := by
  dsimp only
  let u := jordanBlock K d; let topIdx : Fin d := ⟨d - 1, by omega⟩; let φ : (Fin d → K) →ₗ[K] K := LinearMap.proj topIdx
  let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.1 < d - 1 <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.1 < d - 1 <;> simp [h] }
  let projL' : (Fin d → K) →ₗ[K] (Fin (d - 1) → K) := { toFun := fun v i ↦ v ⟨i.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let u' := jordanBlock K (d - 1); let eTop : Fin d → K := Pi.single topIdx 1; let g : Fin (d - 1) → K := Pi.single ⟨d - 2, by omega⟩ 1
  let gWedge (v : ⋀[K]^s (Fin (d - 1) → K)) : ⋀[K]^(s + 1) (Fin (d - 1) → K) :=
    (extCastEquiv (Nat.add_comm 1 s)).toLinearMap (exteriorPower.wedge K (Fin (d - 1) → K) 1 s (exteriorPower.ιMulti K 1 fun _ ↦ g) v)
  let eTopWedge (k : ℕ) : (⋀[K]^k (Fin (d - 1) → K)) →ₗ[K] (⋀[K]^(k + 1) (Fin d → K)) :=
    ((extCastEquiv (Nat.add_comm 1 k)).toLinearMap.comp ((exteriorPower.wedge K (Fin d → K) 1 k) (exteriorPower.ιMulti K 1 fun _ ↦ eTop))).comp (exteriorPower.map k incl)
  have hpi : projL'.comp incl = LinearMap.id := LinearMap.ext fun v ↦ funext fun i ↦ by simp [projL', incl, i.2]
  have hext_pi : ∀ k, (exteriorPower.map k projL').comp (exteriorPower.map k incl) = LinearMap.id := fun k ↦ by rw [← exteriorPower.map_comp, hpi, exteriorPower.map_id]
  have hext_inj : ∀ k, Function.Injective (exteriorPower.map k incl) := fun k ↦ Function.LeftInverse.injective (g := exteriorPower.map k projL') fun x ↦ LinearMap.congr_fun (hext_pi k) x
  have hφ_incl : ∀ w, φ (incl w) = 0 := fun w ↦ by simp [φ, topIdx, incl]
  have hu_incl : ∀ w, u (incl w) = incl (u' w) := fun w ↦ funext fun i ↦ by
    simp only [u, u', jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift, LinearMap.pi_apply, Pi.add_apply, incl, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 < d - 1
    · by_cases h2 : i.1 + 1 < d - 1 <;> simp [h1, h2, show i.1 + 1 < d by omega]
    · simp [h1, show ¬ i.1 + 1 < d by omega]
  have hu_top : u eTop = eTop + incl g := funext fun i ↦ by
    simp only [u, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift, LinearMap.pi_apply, Pi.add_apply, eTop, incl, g, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 + 1 < d
    · have hlt : i.1 < d - 1 := by omega
      simp only [h1, hlt, ↓reduceDIte, LinearMap.proj_apply]; congr 1
      by_cases h2 : i.1 = d - 2
      · rw [show (⟨i.1 + 1, h1⟩ : Fin d) = topIdx from Fin.ext (by simp [topIdx]; omega), show (⟨i.1, hlt⟩ : Fin (d - 1)) = ⟨d - 2, by omega⟩ from Fin.ext h2, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h ↦ h2 (by have := congrArg Fin.val h; simp [topIdx] at this; omega)), Pi.single_eq_of_ne (fun h ↦ h2 (congrArg Fin.val h))]
    · simp [h1, show ¬ i.1 < d - 1 by omega]
  have hext_u_incl : ∀ k w, extMap k u (exteriorPower.map k incl w) = exteriorPower.map k incl (extMap k u' w) := fun k ↦
    LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext hu_incl)
  have heTW_ι : ∀ k (f : Fin k → Fin (d - 1) → K), eTopWedge k (exteriorPower.ιMulti K k f) = exteriorPower.ιMulti K (k + 1) (Fin.cons eTop (incl ∘ f)) := fun k f ↦ by
    simp only [eTopWedge, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe, extCastEquiv_ιMulti]
    congr 1; funext i; refine Fin.cases (by change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.castAdd k 0) = eTop; simp [Fin.append_left]) (fun j ↦ ?_) i
    change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.cast (Nat.add_comm 1 k).symm j.succ) = incl (f j)
    rw [show Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j from Fin.ext (by simp; omega), Fin.append_right]; rfl
  have hc_incl : ∀ k w, extContract φ k (exteriorPower.map (k + 1) incl w) = 0 := fun k ↦ LinearMap.congr_fun <| by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
    simp [exteriorPower.map_apply_ιMulti, extContract_ιMulti, hφ_incl]
  have hc_top : ∀ k v, extContract φ k (eTopWedge k v) = exteriorPower.map k incl v := fun k ↦ LinearMap.congr_fun <| by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, heTW_ι, extContract_ιMulti, exteriorPower.map_apply_ιMulti, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hφ_incl], add_zero]; simp [φ, eTop, topIdx]
  have hdecomp : ∀ k (z : ⋀[K]^(k + 1) (Fin d → K)), ∃ v w, z = eTopWedge k v + exteriorPower.map (k + 1) incl w := fun k z ↦ by
    let π := (exteriorPower.map k projL').comp (extContract φ k)
    have hπs : ∀ v, π (eTopWedge k v) = v := fun v ↦ by simp [π, hc_top, LinearMap.congr_fun (hext_pi k)]
    have hexact : LinearMap.range (exteriorPower.map (k + 1) incl) = LinearMap.ker π := Submodule.eq_of_le_of_finrank_eq
      (fun _ ⟨w, hw⟩ ↦ by rw [LinearMap.mem_ker, ← hw]; simp [π, hc_incl]) (by
        have hrn := LinearMap.finrank_range_add_finrank_ker π
        rw [LinearMap.range_eq_top.mpr (fun v ↦ ⟨eTopWedge k v, hπs v⟩), finrank_top, exteriorPower.finrank_eq, exteriorPower.finrank_eq, finrank_fin_fun, finrank_fin_fun,
          LinearMap.finrank_range_of_inj (hext_inj (k + 1)), exteriorPower.finrank_eq, finrank_fin_fun] at hrn ⊢
        have hc := Nat.choose_succ_succ (d - 1) k; rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hc; omega)
    obtain ⟨w, hw⟩ : z - eTopWedge k (π z) ∈ LinearMap.range (exteriorPower.map (k + 1) incl) := by
      rw [hexact, LinearMap.mem_ker, map_sub, hπs, sub_self]
    exact ⟨π z, w, by rw [hw, add_sub_cancel]⟩
  have hu_eTW : ∀ v, (extMap s u' - 1) v = 0 → (extMap (s + 1) u - 1) (eTopWedge s v) = exteriorPower.map (s + 1) incl (gWedge v) := fun v hv ↦ by
    have hstep : ∀ z, extMap (s + 1) u (eTopWedge s z) = eTopWedge s (extMap s u' z) + exteriorPower.map (s + 1) incl (gWedge (extMap s u' z)) := LinearMap.congr_fun <| by
      change (extMap (s + 1) u).comp (eTopWedge s) = (eTopWedge s).comp (extMap s u') +
        ((exteriorPower.map (s + 1) incl).comp ((extCastEquiv (Nat.add_comm 1 s)).toLinearMap.comp ((exteriorPower.wedge K _ 1 s) (exteriorPower.ιMulti K 1 fun _ ↦ g)))).comp (extMap s u')
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply, heTW_ι, extMap, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe, extCastEquiv_ιMulti]
      rw [show u ∘ Fin.cons eTop (incl ∘ f) = Fin.cons (eTop + incl g) (incl ∘ (u' ∘ f)) from funext (Fin.cases (by simp [hu_top]) fun _ ↦ by simp [hu_incl])]
      let baseF : Fin (s + 1) → Fin d → K := Fin.cons eTop (incl ∘ (u' ∘ f))
      rw [show Fin.cons (eTop + incl g) (incl ∘ (u' ∘ f)) = Function.update baseF 0 (eTop + incl g) from funext (Fin.cases (by simp [baseF]) fun _ ↦ by simp [baseF]),
        (exteriorPower.ιMulti K (s + 1)).map_update_add,
        show Function.update baseF 0 eTop = baseF from funext (Fin.cases (by simp [baseF]) fun _ ↦ by simp [baseF]),
        show Function.update baseF 0 (incl g) = incl ∘ (Fin.append (fun _ : Fin 1 ↦ g) (u' ∘ f) ∘ Fin.cast (Nat.add_comm 1 s).symm) from funext (Fin.cases
          (by simp [baseF, show Fin.cast (Nat.add_comm 1 s).symm 0 = Fin.castAdd s 0 from Fin.ext rfl, Fin.append_left])
          (fun j ↦ by simp [baseF, show Fin.cast (Nat.add_comm 1 s).symm j.succ = Fin.natAdd 1 j from Fin.ext (by simp; omega), Fin.append_right]))]
    rw [LinearMap.sub_apply, Module.End.one_apply, hstep v, sub_eq_zero.mp hv, add_sub_cancel_left]
  have hsub_incl : ∀ w, (extMap (s + 1) u - 1) (exteriorPower.map (s + 1) incl w) = exteriorPower.map (s + 1) incl ((extMap (s + 1) u' - 1) w) := fun w ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hext_u_incl]
  refine ⟨?_, ?_, ?_⟩
  · haveI : Subsingleton (⋀[K]^d (Fin (d - 1) → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)])
    exact fun x y ↦ Subsingleton.elim x y
  · intro v hv; constructor
    · rintro ⟨vtilde, hinv, hc⟩; obtain ⟨v₀, w₀, rfl⟩ := hdecomp s vtilde
      rw [map_add, hc_top, hc_incl, add_zero] at hc; obtain rfl := hext_inj s hc
      rw [map_add, hu_eTW v hv, hsub_incl, ← map_add] at hinv
      exact ⟨-w₀, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left (hext_inj (s + 1) (hinv.trans (map_zero _).symm))).symm⟩
    · rintro ⟨w, hw⟩; exact ⟨eTopWedge s v - exteriorPower.map (s + 1) incl w,
        by rw [map_sub, hu_eTW v hv, hsub_incl, hw, sub_self], by rw [map_sub, hc_top, hc_incl, sub_zero]⟩
  · intro r hrs v x hv hx ⟨w, hw⟩ hpair_ne
    let vtilde := eTopWedge s v - exteriorPower.map (s + 1) incl w
    have hvt_inv : extMap (s + 1) u vtilde = vtilde := sub_eq_zero.mp (by change (extMap (s + 1) u - 1) vtilde = 0; rw [map_sub, hu_eTW v hv, hsub_incl, hw, sub_self])
    have hx_inv : extMap r u (exteriorPower.map r incl x) = exteriorPower.map r incl x := by rw [hext_u_incl, sub_eq_zero.mp hx]
    refine one_le_blockCount_extMap_one_of_wedge_ne (isUnipotent_jordanBlock K d) (by rw [finrank_fin_fun]; omega) (exteriorPower.map r incl x) vtilde hx_inv hvt_inv ?_
    rw [map_sub, extMap_wedge_hom incl r (s + 1) x w]
    haveI : Subsingleton (⋀[K]^(r + (s + 1)) (Fin (d - 1) → K)) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)])
    rw [Subsingleton.elim (exteriorPower.wedge K _ r (s + 1) x w) 0, map_zero, sub_zero]
    have hcomm := extWedge_cons_comm eTop r s (exteriorPower.map r incl x) (exteriorPower.map s incl v)
    dsimp only at hcomm; rw [extMap_wedge_hom incl r s x v] at hcomm; rw [hcomm]
    intro h0
    have h2 : eTopWedge (r + s) (exteriorPower.wedge K _ r s x v) = 0 :=
      (extCastEquiv (by omega : (r + s) + 1 = r + (s + 1))).injective (((smul_eq_zero.mp h0).resolve_left (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))).trans (map_zero _).symm)
    have h3 := congrArg (extContract φ (r + s)) h2; rw [hc_top, map_zero] at h3
    exact hpair_ne (hext_inj (r + s) (h3.trans (map_zero _).symm))

/-- **Lemma 3.2 (Exponential `P`-action on `Λ^r(J_{s + b})` for `b < p`)**:
for `s = p^k`, `1 ≤ b < p`, `b ≤ s`, `u = J_{s+b}`, `E = u^s - 1`, and `derE = derivationExt r E`:
`E^2 = 0`, `Commute E u`, `derE^(b+1) = 0`, `extMap r (u^s) = ∑_{j≤b} (j!)⁻¹ derE^j`, and
`bottomLayerMap (extMap r (u^s) - 1) (extMap r u)` has the same Jordan type as `bottomLayerMap derE (extMap r u)`. -/
theorem n1_extend_r2_lemma32_exp_action (p : ℕ) [Fact p.Prime] [CharP K p]
    {k b : ℕ} (hb1 : 1 ≤ b) (hbp : b < p) (hbs : b ≤ p ^ k) (r : ℕ) :
    let s := p ^ k
    let u := jordanBlock K (s + b)
    let E : Module.End K (Fin (s + b) → K) := u ^ s - 1
    let derE : Module.End K (⋀[K]^r (Fin (s + b) → K)) := derivationExt r E
    have hcomm_u : Commute (extMap r (u ^ s) - 1) (extMap r u) := by rw [← extMap_pow]; exact commute_pow_sub_one (extMap r u) s
    have hcomm_der : Commute derE (extMap r u) := commute_derivationExt_extMap r (commute_pow_sub_one u s)
    E ^ 2 = 0 ∧ Commute E u ∧ derE ^ (b + 1) = 0 ∧
    extMap r (u ^ s) = ∑ j ∈ Finset.range (b + 1), ((j.factorial : K)⁻¹) • derE ^ j ∧
    ∀ c m : ℕ,
      blockCount (bottomLayerMap (extMap r (u ^ s) - 1) (extMap r u) hcomm_u c) m =
        blockCount (bottomLayerMap derE (extMap r u) hcomm_der c) m := by
  classical; dsimp only
  let s := p ^ k; let u := jordanBlock K (s + b); let E := u ^ s - 1; let derE := derivationExt r E
  have hE_eq : E = shift K (s + b) ^ s := by have h := sub_one_pow_prime_pow p u k; rw [jordanBlock_sub_one] at h; exact h.symm
  have hE2 : E ^ 2 = 0 := LinearMap.ext fun v ↦ funext fun i ↦ by rw [hE_eq, sq, ← pow_add, shift_pow_apply]; simp [show ¬ i.1 + (s + s) < s + b by omega]
  have hrankE : finrank K (LinearMap.range E) ≤ b := by
    let W : Submodule K (Fin (s + b) → K) :=
      { carrier := {v | ∀ i : Fin (s + b), b ≤ i.1 → v i = 0}, zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi], smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi] }
    let eW : W ≃ₗ[K] (Fin b → K) :=
      { toFun := fun v i ↦ v.1 ⟨i.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ ⟨fun i ↦ if h : i.1 < b then v ⟨i.1, h⟩ else 0, fun i hi ↦ by simp [Nat.not_lt.mpr hi]⟩
        left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by by_cases h : i.1 < b <;> [simp [h]; simp [h, v.2 i (by omega)]]
        right_inv := fun v ↦ funext fun i ↦ by simp [i.2] }
    exact le_trans (Submodule.finrank_mono fun _ ⟨v, hv⟩ i hi ↦ by rw [← hv, hE_eq, shift_pow_apply]; simp [show ¬ i.1 + s < s + b by omega]) (by rw [eW.finrank_eq, finrank_fin_fun])
  have hder_pow : derE ^ (b + 1) = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply, derE, derivationExt_pow_of_sq_zero r hE2 (b + 1) v]
    rw [Finset.sum_eq_zero fun S hS ↦ ιMulti_eq_zero_of_card_gt_finrank_range r v S (by rw [(Finset.mem_powersetCard.mp hS).2]; omega), smul_zero]
  have hexp : extMap r (u ^ s) = ∑ j ∈ Finset.range (b + 1), ((j.factorial : K)⁻¹) • derE ^ j := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.sum_apply, show u ^ s = 1 + E by simp [E], extMap, exteriorPower.map_apply_ιMulti,
      show ((1 + E : Module.End K _) ∘ v) = (fun i ↦ E (v i)) + v from funext fun i ↦ by simp [add_comm]]
    rw [((exteriorPower.ιMulti K r).toMultilinearMap.map_add_univ (fun i ↦ E (v i)) v).trans (Finset.sum_congr rfl fun _ _ ↦ rfl),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin r) ↦ S.card ≤ b),
      Finset.sum_eq_zero fun S hS ↦ ιMulti_eq_zero_of_card_gt_finrank_range r v S (by have := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2; omega), add_zero,
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (b + 1)) fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < p := by have := Finset.mem_range.mp hj; omega
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [LinearMap.smul_apply, derivationExt_pow_of_sq_zero r hE2 j v, smul_smul, inv_mul_cancel₀ (natCast_factorial_ne_zero p hjlt), one_smul]
    exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩) fun _ _ ↦ rfl
  refine ⟨hE2, commute_pow_sub_one u s, hder_pow, hexp, fun c m ↦ ?_⟩
  let U : Module.End K (⋀[K]^r (Fin (s + b) → K)) := ∑ j ∈ Finset.range b, (((j + 1).factorial : K)⁻¹) • derE ^ j
  have hfac : extMap r (u ^ s) - 1 = derE * U := by
    rw [hexp, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, ← pow_succ']
  have hcommU : Commute derE U := Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl derE) j).smul_right _
  let R : Module.End K (⋀[K]^r (Fin (s + b) → K)) := -(U - 1)
  have hR_eq : R = -(derE * ∑ j ∈ Finset.range (b - 1), (((j + 2).factorial : K)⁻¹) • derE ^ j) := by
    have hUs : U = (∑ j ∈ Finset.range (b - 1), (((j + 2).factorial : K)⁻¹) • derE ^ (j + 1)) + 1 := by
      change ∑ j ∈ Finset.range b, _ = _; rw [show b = (b - 1) + 1 by omega, Finset.sum_range_succ']; simp [Nat.factorial_one]
    simp only [R, hUs, add_sub_cancel_right, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, ← pow_succ'])
  have hR_nil : R ^ (b + 1) = 0 := by
    have hQ : Commute derE (∑ j ∈ Finset.range (b - 1), (((j + 2).factorial : K)⁻¹) • derE ^ j) :=
      Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl derE) j).smul_right _
    rw [hR_eq, neg_pow, hQ.mul_pow, hder_pow, zero_mul, mul_zero]
  let Uinv : Module.End K (⋀[K]^r (Fin (s + b) → K)) := ∑ j ∈ Finset.range (b + 1), R ^ j
  have hU_eq : U = 1 - R := by simp [R]
  have hUinvU : Uinv * U = 1 := by rw [hU_eq, geom_sum_mul_neg, hR_nil, sub_zero]
  have hUUinv : U * Uinv = 1 := by
    have hc : Commute Uinv (1 - R) := Commute.sum_left _ _ _ fun j _ ↦ (Commute.one_right _).sub_right (Commute.pow_left (Commute.refl R) j)
    rw [hU_eq, ← hc, geom_sum_mul_neg, hR_nil, sub_zero]
  have hcomm_Uinv : Commute U Uinv := by rw [Commute, SemiconjBy, hUUinv, hUinvU]
  have hcommR : Commute derE R := by rw [show R = 1 - U by simp [R]]; exact (Commute.one_right _).sub_right hcommU
  have hcomm_dUinv : Commute derE Uinv := Commute.sum_right _ _ _ fun j _ ↦ hcommR.pow_right j
  exact blockCount_bottomLayerMap_of_eq_ker_range _ _
    (fun n ↦ by
      rw [hfac, hcommU.mul_pow]; ext y; simp only [LinearMap.mem_ker, Module.End.mul_apply]
      have hUinv_n : Uinv ^ n * U ^ n = 1 := by rw [← hcomm_Uinv.symm.mul_pow, hUinvU, one_pow]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [← Module.End.mul_apply, (hcommU.pow_left n).pow_right n, Module.End.mul_apply, h0, map_zero]⟩
      have h2 := congrArg (Uinv ^ n) h0
      rw [map_zero, ← Module.End.mul_apply, ← (hcomm_dUinv.pow_left n).pow_right n, Module.End.mul_apply, ← Module.End.mul_apply (Uinv ^ n), hUinv_n, Module.End.one_apply] at h2; exact h2)
    (fun n ↦ by
      rw [hfac, hcommU.mul_pow]
      exact LinearMap.range_comp_of_range_eq_top (derE ^ n) (LinearMap.range_eq_top.mpr fun y ↦
        ⟨(Uinv ^ n) y, by change (U ^ n * Uinv ^ n) y = y; rw [← hcomm_Uinv.mul_pow, hUUinv, one_pow]; rfl⟩)) c m

end

end OddPJordan
