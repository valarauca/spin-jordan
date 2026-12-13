/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.Iterate
import ForMathlib.LinearAlgebra.Subquotient

/-!
# Bigraded Endomorphism Layers, Canonical Shifts, Functoriality, and Vanishing

This file develops the algebraic theory of the bigraded layer subquotients
`Layer N a b = (ker (N ^ (a + 1)) ⊓ range (N ^ b)) / (ker (N ^ a) ⊔ range (N ^ (b + 1)))`,
together with `BottomLayer N k` and `TopLayer N k`, for an arbitrary module endomorphism
`N : Module.End R M`.

## Main definitions

* `Module.End.Layer`, `Module.End.BottomLayer`, `Module.End.TopLayer`: bigraded, bottom, and top
  layer subquotients.
* `Module.End.Layer.shiftToBottom`, `Module.End.Layer.equivOfAddEq`,
  `Module.End.Layer.shiftEquiv`, `Module.End.BottomLayer.shiftEquiv`: unconditional canonical
  shift isomorphisms.
* `Module.End.Layer.map`, `Module.End.Layer.equiv`, `Module.End.BottomLayer.map`,
  `Module.End.BottomLayer.equiv`: semilinear functoriality under intertwining maps.

## Main results

* `Module.End.Layer.shiftToBottom_natural`, `Module.End.Layer.equivOfAddEq_natural`: semilinear
  naturality of canonical shifts.
* `Module.End.Layer.subsingleton_of_range_pow_eq_of_le`,
  `Module.End.Layer.subsingleton_of_ker_pow_eq_of_le`: sharp `m ≤ a + b` vanishing criteria.
-/

namespace Module.End

open LinearMap

section Base

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The `(a, b)` bigraded layer subquotient of `N : Module.End R M`. -/
abbrev Layer (N : Module.End R M) (a b : ℕ) : Type _ :=
  ↥(ker (N ^ (a + 1)) ⊓ range (N ^ b)) ⧸ (ker (N ^ a) ⊔ range (N ^ (b + 1))).submoduleOf _

/-- The `k`-th bottom layer `(ker N ⊓ range (N ^ k)) / (ker N ⊓ range (N ^ (k + 1)))`. -/
abbrev BottomLayer (N : Module.End R M) (k : ℕ) : Type _ :=
  ↥(ker N ⊓ range (N ^ k)) ⧸ (ker N ⊓ range (N ^ (k + 1))).submoduleOf _

/-- The `k`-th top layer `ker (N ^ (k + 1)) / (ker (N ^ k) ⊔ (range N ⊓ ker (N ^ (k + 1))))`. -/
abbrev TopLayer (N : Module.End R M) (k : ℕ) : Type _ :=
  ↥(ker (N ^ (k + 1))) ⧸ (ker (N ^ k) ⊔ (range N ⊓ ker (N ^ (k + 1)))).submoduleOf _

section ShiftsAndVanishing

variable (N : Module.End R M)

/-- Canonical identification `Layer N 0 k ≃ₗ[R] BottomLayer N k`. -/
def Layer.equivBottomLayer (k : ℕ) : Layer N 0 k ≃ₗ[R] BottomLayer N k :=
  Submodule.subquotientEquivOfEq (by simp)
    (by simp [Module.End.one_eq_id, inf_left_comm, inf_assoc])

/-- Canonical identification `Layer N k 0 ≃ₗ[R] TopLayer N k`. -/
def Layer.equivTopLayer (k : ℕ) : Layer N k 0 ≃ₗ[R] TopLayer N k :=
  Submodule.subquotientEquivOfEq (by simp [Module.End.one_eq_id]) (by
    have hle : ker (N ^ k) ≤ ker (N ^ (k + 1)) := (iterateKer N).mono k.le_succ
    simp only [pow_zero, zero_add, pow_one, Module.End.one_eq_id, range_id, inf_top_eq]
    rw [sup_comm (ker (N ^ k)), ← inf_sup_assoc_of_le _ hle,
      inf_of_le_right (sup_le hle inf_le_right), sup_comm, inf_comm (range N)])

/-- Unconditional canonical shift isomorphism `Layer N a b ≃ₗ[R] BottomLayer N (a + b)`
induced by `N ^ a`. -/
noncomputable def Layer.shiftToBottom (a b : ℕ) : Layer N a b ≃ₗ[R] BottomLayer N (a + b) :=
  let hp : ker (N ^ (a + 1)) ⊓ range (N ^ b) ≤ (ker N ⊓ range (N ^ (a + b))).comap (N ^ a) :=
    fun _ ⟨hker, y, hy⟩ =>
      ⟨by simpa [pow_succ', Module.End.mul_apply] using hker,
       ⟨y, by rw [← hy, ← Module.End.mul_apply, ← pow_add]⟩⟩
  let hq : (ker (N ^ (a + 1)) ⊓ range (N ^ b)) ⊓ (ker (N ^ a) ⊔ range (N ^ (b + 1))) ≤
      (ker N ⊓ range (N ^ (a + b + 1))).comap (N ^ a) := fun _ ⟨⟨hker, _⟩, hx⟩ => by
    refine ⟨by simpa [pow_succ', Module.End.mul_apply] using hker, ?_⟩
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, by rw [map_add, mem_ker.mp hu, zero_add, ← Module.End.mul_apply,
      ← pow_add, add_assoc]⟩
  LinearEquiv.ofBijective (Submodule.subquotientMap (N ^ a) hp hq)
    ⟨(Submodule.subquotientMap_injective_iff (N ^ a) hp hq).mpr fun x ⟨_, _, w, hw⟩ => by
        have hsub : x - (N ^ (b + 1)) w ∈ ker (N ^ a) := by
          rw [mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, ← add_assoc, hw, sub_self]
        simpa [sub_add_cancel] using Submodule.add_mem_sup hsub
          (mem_range.mpr ⟨w, rfl⟩ : (N ^ (b + 1)) w ∈ range (N ^ (b + 1))),
     fun z => Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ => by
       obtain ⟨w, hw⟩ := hy.2
       have hx : (N ^ b) w ∈ ker (N ^ (a + 1)) ⊓ range (N ^ b) :=
         ⟨mem_ker.mpr (by rw [← Module.End.mul_apply, ← pow_add, add_right_comm, pow_succ',
           Module.End.mul_apply, hw, mem_ker.mp hy.1]), ⟨w, rfl⟩⟩
       refine ⟨Submodule.Quotient.mk ⟨(N ^ b) w, hx⟩,
         congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
       change (N ^ a) ((N ^ b) w) = y
       rw [← Module.End.mul_apply, ← pow_add, hw]⟩

@[simp]
theorem Layer.shiftToBottom_mk (a b : ℕ) {x : M} (hx : x ∈ ker (N ^ (a + 1)) ⊓ range (N ^ b)) :
    Layer.shiftToBottom N a b (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(N ^ a) x,
        ⟨by simpa [pow_succ', Module.End.mul_apply] using hx.1,
         let ⟨y, hy⟩ := hx.2; ⟨y, by rw [← hy, ← Module.End.mul_apply, ← pow_add]⟩⟩⟩ :=
  rfl

/-- Full diagonal shift invariance for any two layers with `a₁ + b₁ = a₂ + b₂`. -/
noncomputable def Layer.equivOfAddEq {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₁ = a₂ + b₂) :
    Layer N a₁ b₁ ≃ₗ[R] Layer N a₂ b₂ :=
  (Layer.shiftToBottom N a₁ b₁).trans
    ((Submodule.subquotientEquivOfEq (by rw [h]) (by rw [h])).trans
      (Layer.shiftToBottom N a₂ b₂).symm)

theorem Layer.equivOfAddEq_trans {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : a₁ + b₁ = a₂ + b₂) (h₂ : a₂ + b₂ = a₃ + b₃) :
    (Layer.equivOfAddEq N h₁).trans (Layer.equivOfAddEq N h₂) =
      Layer.equivOfAddEq N (h₁.trans h₂) := by
  ext x
  apply (Layer.shiftToBottom N a₃ b₃).injective
  simp only [LinearEquiv.trans_apply, Layer.equivOfAddEq, LinearEquiv.apply_symm_apply]
  generalize Layer.shiftToBottom N a₁ b₁ x = y
  exact Submodule.Quotient.induction_on _ y fun ⟨_, _⟩ => rfl

/-- Diagonal shift isomorphism `Layer N (a + c) b ≃ₗ[R] Layer N a (b + c)`. -/
noncomputable def Layer.shiftEquiv (a b c : ℕ) : Layer N (a + c) b ≃ₗ[R] Layer N a (b + c) :=
  Layer.equivOfAddEq N (by omega)

@[simp]
theorem Layer.shiftEquiv_mk (a b c : ℕ) {x : M}
    (hx : x ∈ ker (N ^ (a + c + 1)) ⊓ range (N ^ b)) :
    Layer.shiftEquiv N a b c (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(N ^ c) x,
        ⟨by rw [SetLike.mem_coe, mem_ker, ← Module.End.mul_apply, ← pow_add, add_right_comm,
            mem_ker.mp hx.1],
         let ⟨y, hy⟩ := hx.2; ⟨y, by rw [← hy, ← Module.End.mul_apply, ← pow_add, add_comm]⟩⟩⟩ := by
  apply (Layer.shiftToBottom N a (b + c)).injective
  simp only [Layer.shiftEquiv, Layer.equivOfAddEq, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Layer.shiftToBottom_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (show (N ^ (a + c)) x = (N ^ a) ((N ^ c) x) by
      rw [← Module.End.mul_apply, ← pow_add]))

/-- Canonical isomorphism `TopLayer N k ≃ₗ[R] BottomLayer N k` induced by `N ^ k`. -/
noncomputable def BottomLayer.shiftEquiv (k : ℕ) : TopLayer N k ≃ₗ[R] BottomLayer N k :=
  (Layer.equivTopLayer N k).symm.trans (Layer.shiftToBottom N k 0)

@[simp]
theorem BottomLayer.shiftEquiv_mk (k : ℕ) {x : M} (hx : x ∈ ker (N ^ (k + 1))) :
    BottomLayer.shiftEquiv N k (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(N ^ k) x,
        ⟨by simpa [pow_succ', Module.End.mul_apply] using hx, ⟨x, rfl⟩⟩⟩ :=
  rfl

/-- Under `N ^ (k + 1) = 0`, `M ⧸ (ker (N ^ k) ⊔ range N)` is isomorphic to `BottomLayer N k`. -/
noncomputable def BottomLayer.quotSupEquivOfPowEqZero {k : ℕ} (hN : N ^ (k + 1) = 0) :
    (M ⧸ (ker (N ^ k) ⊔ range N)) ≃ₗ[R] BottomLayer N k :=
  (Submodule.quotientEquivSubquotientTop _).trans
    ((Submodule.subquotientEquivOfEq (by simp [hN]) (by simp [hN])).trans
      (BottomLayer.shiftEquiv N k))

/-- Under `N ^ (k + 1) = 0`, `BottomLayer N k` identifies with `range (N ^ k)`. -/
def BottomLayer.equivRangeOfPowEqZero {k : ℕ} (hN : N ^ (k + 1) = 0) :
    BottomLayer N k ≃ₗ[R] ↥(range (N ^ k)) :=
  (Submodule.quotEquivOfEqBot _ (by ext ⟨_, _⟩; simp [hN, Submodule.submoduleOf])).trans
    (LinearEquiv.ofEq _ _ (inf_of_le_right fun _ ⟨y, hy⟩ => by
      rw [← hy, mem_ker, ← Module.End.mul_apply, ← pow_succ', hN, zero_apply]))

@[simp]
theorem BottomLayer.equivRangeOfPowEqZero_mk {k : ℕ} (hN : N ^ (k + 1) = 0) {x : M}
    (hx : x ∈ ker N ⊓ range (N ^ k)) :
    (BottomLayer.equivRangeOfPowEqZero N hN (Submodule.Quotient.mk ⟨x, hx⟩) : M) = x :=
  rfl

theorem BottomLayer.smul_mk_eq_zero_iff {k : ℕ} (hN : N ^ (k + 1) = 0) {x : M}
    (hx : x ∈ ker N ⊓ range (N ^ k)) {c : R} :
    c • (Submodule.Quotient.mk ⟨x, hx⟩ : BottomLayer N k) = 0 ↔ c • x = 0 := by
  rw [← (BottomLayer.equivRangeOfPowEqZero N hN).map_eq_zero_iff, map_smul, Subtype.ext_iff,
    Submodule.coe_smul, ZeroMemClass.coe_zero, equivRangeOfPowEqZero_mk]

theorem Layer.subsingleton_iff (a b : ℕ) :
    Subsingleton (Layer N a b) ↔
      ker (N ^ (a + 1)) ⊓ range (N ^ b) ≤ ker (N ^ a) ⊔ range (N ^ (b + 1)) :=
  Submodule.subquotient_subsingleton_iff _ _

theorem BottomLayer.subsingleton_iff (k : ℕ) :
    Subsingleton (BottomLayer N k) ↔ ker N ⊓ range (N ^ k) ≤ range (N ^ (k + 1)) := by
  rw [Submodule.subquotient_subsingleton_iff, le_inf_iff]
  exact ⟨fun h => h.2, fun h => ⟨inf_le_left, h⟩⟩

theorem Layer.subsingleton_iff_bottomLayer (a b : ℕ) :
    Subsingleton (Layer N a b) ↔ Subsingleton (BottomLayer N (a + b)) :=
  (Layer.shiftToBottom N a b).toEquiv.subsingleton_congr

theorem Layer.subsingleton_of_range_pow_eq_of_le {m a b : ℕ}
    (h : range (N ^ (m + 1)) = range (N ^ m)) (hm : m ≤ a + b) :
    Subsingleton (Layer N a b) := by
  rw [Layer.subsingleton_iff_bottomLayer, BottomLayer.subsingleton_iff,
    range_pow_eq_of_range_pow_succ_eq N h hm,
    range_pow_eq_of_range_pow_succ_eq N h (Nat.le_succ_of_le hm)]
  exact inf_le_right

theorem Layer.subsingleton_of_ker_pow_eq_of_le {m a b : ℕ}
    (h : ker (N ^ (m + 1)) = ker (N ^ m)) (hm : m ≤ a + b) :
    Subsingleton (Layer N a b) := by
  rw [((Layer.shiftToBottom N a b).trans (BottomLayer.shiftEquiv N (a + b)).symm).toEquiv
    |>.subsingleton_congr, Submodule.subquotient_subsingleton_iff,
    ker_pow_eq_of_ker_pow_succ_eq N h hm, ker_pow_eq_of_ker_pow_succ_eq N h (Nat.le_succ_of_le hm)]
  exact le_sup_left

theorem Layer.subsingleton_of_surjective (hN : Function.Surjective N) (a b : ℕ) :
    Subsingleton (Layer N a b) :=
  Layer.subsingleton_of_range_pow_eq_of_le N
    (by simp [range_eq_top.mpr hN, Module.End.one_eq_id]) (Nat.zero_le _)

theorem Layer.subsingleton_of_injective (hN : Function.Injective N) (a b : ℕ) :
    Subsingleton (Layer N a b) :=
  Layer.subsingleton_of_ker_pow_eq_of_le N
    (by simp [ker_eq_bot.mpr hN, Module.End.one_eq_id]) (Nat.zero_le _)

theorem Layer.subsingleton_of_pow_eq_zero_of_le {m a b : ℕ} (hN : N ^ m = 0) (hm : m ≤ a + b) :
    Subsingleton (Layer N a b) :=
  Layer.subsingleton_of_range_pow_eq_of_le N (by simp [pow_succ, hN]) hm

end ShiftsAndVanishing

/-- For the zero endomorphism `0 : Module.End R M`, `BottomLayer 0 0 ≃ₗ[R] M`. -/
def BottomLayer.zeroZeroEquiv : BottomLayer (0 : Module.End R M) 0 ≃ₗ[R] M :=
  (BottomLayer.equivRangeOfPowEqZero (0 : Module.End R M) (pow_one 0)).trans
    ((LinearEquiv.ofEq _ _ (by rw [pow_zero, Module.End.one_eq_id, range_id])).trans
      Submodule.topEquiv)

/-- For the zero endomorphism `0 : Module.End R M`, `BottomLayer 0 k` vanishes for `k ≥ 1`. -/
theorem BottomLayer.subsingleton_zero {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (BottomLayer (0 : Module.End R M) k) := by
  simpa using (Layer.subsingleton_iff_bottomLayer (0 : Module.End R M) 0 k).mp
    (Layer.subsingleton_of_pow_eq_zero_of_le (0 : Module.End R M) (pow_one 0) (by omega))

section Functoriality

variable {R' M' : Type*} [Ring R'] [AddCommGroup M'] [Module R' M']
  {σ : R →+* R'} {N : Module.End R M} {N' : Module.End R' M'}

section Maps

variable {T : M →ₛₗ[σ] M'} (hT : T ∘ₛₗ N = N' ∘ₛₗ T)

/-- Semilinear map `Layer N a b →ₛₗ[σ] Layer N' a b` induced by an intertwining map `T`. -/
def Layer.map (a b : ℕ) : Layer N a b →ₛₗ[σ] Layer N' a b :=
  Submodule.subquotientMap T
    (fun _ hx => ⟨mapsTo_ker_pow hT (a + 1) hx.1, mapsTo_range_pow hT b hx.2⟩)
    (fun _ ⟨_, hx⟩ => by
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      change T (u + v) ∈ ker (N' ^ a) ⊔ range (N' ^ (b + 1))
      rw [map_add]
      exact Submodule.add_mem_sup (mapsTo_ker_pow hT a hu) (mapsTo_range_pow hT (b + 1) hv))

@[simp]
theorem Layer.map_mk (a b : ℕ) {x : M} (hx : x ∈ ker (N ^ (a + 1)) ⊓ range (N ^ b)) :
    Layer.map hT a b (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨T x, ⟨mapsTo_ker_pow hT (a + 1) hx.1, mapsTo_range_pow hT b hx.2⟩⟩ :=
  rfl

/-- Semilinear map `BottomLayer N k →ₛₗ[σ] BottomLayer N' k` induced by an intertwining map. -/
def BottomLayer.map (k : ℕ) : BottomLayer N k →ₛₗ[σ] BottomLayer N' k :=
  Submodule.subquotientMap T
    (fun _ hx => ⟨mapsTo_ker_pow hT 1 (by simpa using hx.1), mapsTo_range_pow hT k hx.2⟩)
    (fun _ ⟨_, hx⟩ =>
      ⟨mapsTo_ker_pow hT 1 (by simpa using hx.1), mapsTo_range_pow hT (k + 1) hx.2⟩)

@[simp]
theorem BottomLayer.map_mk (k : ℕ) {x : M} (hx : x ∈ ker N ⊓ range (N ^ k)) :
    BottomLayer.map hT k (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk
        ⟨T x, ⟨mapsTo_ker_pow hT 1 (by simpa using hx.1), mapsTo_range_pow hT k hx.2⟩⟩ :=
  rfl

theorem Layer.shiftToBottom_natural (a b : ℕ) (x : Layer N a b) :
    Layer.shiftToBottom N' a b (Layer.map hT a b x) =
      BottomLayer.map hT (a + b) (Layer.shiftToBottom N a b x) :=
  Submodule.Quotient.induction_on _ x fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (comp_pow_eq_pow_comp hT a) v).symm)

theorem Layer.equivOfAddEq_natural {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₁ = a₂ + b₂) (x : Layer N a₁ b₁) :
    Layer.equivOfAddEq N' h (Layer.map hT a₁ b₁ x) =
      Layer.map hT a₂ b₂ (Layer.equivOfAddEq N h x) := by
  apply (Layer.shiftToBottom N' a₂ b₂).injective
  rw [Layer.shiftToBottom_natural, Layer.equivOfAddEq, Layer.equivOfAddEq]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Layer.shiftToBottom_natural]
  generalize Layer.shiftToBottom N a₁ b₁ x = y
  exact Submodule.Quotient.induction_on _ y fun ⟨_, _⟩ => rfl

end Maps

@[simp]
theorem Layer.map_id (N : Module.End R M) (a b : ℕ) :
    Layer.map (rfl : LinearMap.id ∘ₗ N = N ∘ₗ LinearMap.id) a b = LinearMap.id :=
  Submodule.subquotientMap_id _ _

@[simp]
theorem BottomLayer.map_id (N : Module.End R M) (k : ℕ) :
    BottomLayer.map (rfl : LinearMap.id ∘ₗ N = N ∘ₗ LinearMap.id) k = LinearMap.id :=
  Submodule.subquotientMap_id _ _

section Comp

variable {R'' M'' : Type*} [Ring R''] [AddCommGroup M''] [Module R'' M'']
  {σ₂ : R' →+* R''} {σ₃ : R →+* R''} [RingHomCompTriple σ σ₂ σ₃]
  {N'' : Module.End R'' M''} {T₁ : M →ₛₗ[σ] M'} {T₂ : M' →ₛₗ[σ₂] M''}
  (h₁ : T₁ ∘ₛₗ N = N' ∘ₛₗ T₁) (h₂ : T₂ ∘ₛₗ N' = N'' ∘ₛₗ T₂)
  (h₁₂ : (T₂ ∘ₛₗ T₁) ∘ₛₗ N = N'' ∘ₛₗ (T₂ ∘ₛₗ T₁))

theorem Layer.map_comp (a b : ℕ) :
    Layer.map h₁₂ a b = (Layer.map h₂ a b).comp (Layer.map h₁ a b) :=
  (Submodule.subquotientMap_comp _ _ _ _ _ _).symm

theorem BottomLayer.map_comp (k : ℕ) :
    BottomLayer.map h₁₂ k = (BottomLayer.map h₂ k).comp (BottomLayer.map h₁ k) :=
  (Submodule.subquotientMap_comp _ _ _ _ _ _).symm

end Comp

theorem Layer.map_pow {N T : Module.End R M} (hT : T ∘ₗ N = N ∘ₗ T) (a b r : ℕ) :
    Layer.map hT a b ^ r = Layer.map (comp_pow_eq_pow_comp hT.symm r).symm a b :=
  Submodule.subquotientMap_pow _ _ r _ _

theorem BottomLayer.map_pow {N T : Module.End R M} (hT : T ∘ₗ N = N ∘ₗ T) (k r : ℕ) :
    BottomLayer.map hT k ^ r = BottomLayer.map (comp_pow_eq_pow_comp hT.symm r).symm k :=
  Submodule.subquotientMap_pow _ _ r _ _

theorem BottomLayer.map_pow_eq_zero {N T : Module.End R M} (hT : T ∘ₗ N = N ∘ₗ T) {r : ℕ}
    (hr : T ^ r = 0) (k : ℕ) : BottomLayer.map hT k ^ r = 0 := by
  rw [BottomLayer.map_pow]
  exact LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (by change (T ^ r) v = 0; rw [hr]; rfl))

@[simp]
theorem Layer.map_zero (N : Module.End R M) (N' : Module.End R' M') (a b : ℕ) :
    Layer.map (by ext; simp : (0 : M →ₛₗ[σ] M') ∘ₛₗ N = N' ∘ₛₗ 0) a b = 0 :=
  Submodule.subquotientMap_zero _ _

@[simp]
theorem BottomLayer.map_zero (N : Module.End R M) (N' : Module.End R' M') (k : ℕ) :
    BottomLayer.map (by ext; simp : (0 : M →ₛₗ[σ] M') ∘ₛₗ N = N' ∘ₛₗ 0) k = 0 :=
  Submodule.subquotientMap_zero _ _

theorem BottomLayer.map_neg {T : M →ₛₗ[σ] M'}
    (h : T ∘ₛₗ N = N' ∘ₛₗ T) (h' : (-T) ∘ₛₗ N = N' ∘ₛₗ (-T)) (k : ℕ) :
    BottomLayer.map h' k = -BottomLayer.map h k :=
  Submodule.subquotientMap_neg _ _ _ _

section AddSub

variable {T₁ T₂ : M →ₛₗ[σ] M'} (h₁ : T₁ ∘ₛₗ N = N' ∘ₛₗ T₁) (h₂ : T₂ ∘ₛₗ N = N' ∘ₛₗ T₂)

theorem BottomLayer.map_add (h₁₂ : (T₁ + T₂) ∘ₛₗ N = N' ∘ₛₗ (T₁ + T₂)) (k : ℕ) :
    BottomLayer.map h₁₂ k = BottomLayer.map h₁ k + BottomLayer.map h₂ k :=
  Submodule.subquotientMap_add _ _ _ _ _ _

theorem BottomLayer.map_sub (h₁₂ : (T₁ - T₂) ∘ₛₗ N = N' ∘ₛₗ (T₁ - T₂)) (k : ℕ) :
    BottomLayer.map h₁₂ k = BottomLayer.map h₁ k - BottomLayer.map h₂ k := by
  have hneg : (-T₂) ∘ₛₗ N = N' ∘ₛₗ (-T₂) := by rw [neg_comp, comp_neg, h₂]
  have hadd := BottomLayer.map_add h₁ hneg (by rw [add_comp, comp_add, h₁, hneg]) k
  rw [BottomLayer.map_neg h₂] at hadd
  simpa only [sub_eq_add_neg] using hadd

end AddSub

theorem BottomLayer.map_smul {R₁ R₂ M₁ M₂ : Type*} [Ring R₁] [CommRing R₂]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R₁ M₁] [Module R₂ M₂] {τ : R₁ →+* R₂}
    {N₁ : Module.End R₁ M₁} {N₂ : Module.End R₂ M₂} {T : M₁ →ₛₗ[τ] M₂} (c : R₂)
    (h : T ∘ₛₗ N₁ = N₂ ∘ₛₗ T) (hc : (c • T) ∘ₛₗ N₁ = N₂ ∘ₛₗ (c • T)) (k : ℕ) :
    BottomLayer.map hc k = c • BottomLayer.map h k :=
  Submodule.subquotientMap_smul c _ _ _ _

@[simp]
theorem Layer.map_self_eq_zero (N : Module.End R M) (a b : ℕ) :
    Layer.map (rfl : N ∘ₗ N = N ∘ₗ N) a b = 0 :=
  Submodule.subquotientMap_eq_zero_of_le N _ _ fun _ hx =>
    Submodule.mem_sup_left (by simpa [ker_pow_succ] using hx.1)

@[simp]
theorem BottomLayer.map_self_eq_zero (N : Module.End R M) (k : ℕ) :
    BottomLayer.map (rfl : N ∘ₗ N = N ∘ₗ N) k = 0 :=
  Submodule.subquotientMap_eq_zero_of_le N _ _ fun _ hx => by
    simp [LinearMap.mem_ker.mp hx.1]

theorem Layer.map_comp_eq_id_of_retract {σ' : R' →+* R} [RingHomCompTriple σ σ' (RingHom.id R)]
    {i : M →ₛₗ[σ] M'} {r : M' →ₛₗ[σ'] M}
    (hi : i ∘ₛₗ N = N' ∘ₛₗ i) (hr : r ∘ₛₗ N' = N ∘ₛₗ r) (hri : r ∘ₛₗ i = LinearMap.id) (a b : ℕ) :
    (Layer.map hr a b).comp (Layer.map hi a b) = LinearMap.id := by
  rw [← Layer.map_comp hi hr (by rw [hri]; rfl)]
  simp [hri]

section Equivs

variable {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (e : M ≃ₛₗ[σ] M') (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap)

/-- Semilinear equivalence `Layer N a b ≃ₛₗ[σ] Layer N' a b` induced by an intertwining equiv. -/
def Layer.equiv (a b : ℕ) : Layer N a b ≃ₛₗ[σ] Layer N' a b :=
  LinearEquiv.ofLinearMap (Layer.map he a b) (Layer.map (symm_comp_eq_comp_symm he) a b)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => by simp)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => by simp)

@[simp]
theorem Layer.equiv_apply (a b : ℕ) (x : Layer N a b) :
    Layer.equiv e he a b x = Layer.map he a b x :=
  rfl

/-- Semilinear equivalence `BottomLayer N k ≃ₛₗ[σ] BottomLayer N' k` derived from `Layer.equiv`. -/
def BottomLayer.equiv (k : ℕ) : BottomLayer N k ≃ₛₗ[σ] BottomLayer N' k :=
  (Layer.equivBottomLayer N k).symm.trans
    ((Layer.equiv e he 0 k).trans (Layer.equivBottomLayer N' k))

@[simp]
theorem BottomLayer.equiv_apply (k : ℕ) (x : BottomLayer N k) :
    BottomLayer.equiv e he k x = BottomLayer.map he k x :=
  Submodule.Quotient.induction_on _ x fun ⟨_, _⟩ => rfl

theorem BottomLayer.equiv_natural {T : Module.End R M} {T' : Module.End R' M'}
    (hT : T ∘ₗ N = N ∘ₗ T) (hT' : T' ∘ₗ N' = N' ∘ₗ T')
    (heT : e.toLinearMap ∘ₛₗ T = T' ∘ₛₗ e.toLinearMap) (k : ℕ) :
    (BottomLayer.equiv e he k).toLinearMap ∘ₛₗ BottomLayer.map hT k =
      BottomLayer.map hT' k ∘ₛₗ (BottomLayer.equiv e he k).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun heT v))

end Equivs

/-- Preimage in `ker (N ^ m) ⊓ range ((N ^ m) ^ q)` of `ker Nq ⊓ range (Nq ^ t)` for
`Nq = BottomLayer.map (Commute.self_pow N m).eq q` and `t < m`. -/
theorem BottomLayer.comap_ker_inf_range_pow_map_pow (N : Module.End R M) {m q t : ℕ} (ht : t < m) :
    let A := ker (N ^ m) ⊓ range ((N ^ m) ^ q)
    let B := ker (N ^ m) ⊓ range ((N ^ m) ^ (q + 1))
    let Nq := BottomLayer.map (Commute.self_pow N m).eq q
    (ker Nq ⊓ range (Nq ^ t)).comap (B.submoduleOf A).mkQ =
      ((ker N ⊓ range (N ^ (q * m + t))) ⊔
        (ker (N ^ (m - t)) ⊓ range (N ^ ((q + 1) * m - 1))) ⊔ B).submoduleOf A := by
  intro A B Nq
  have hpow : ∀ k, (N ^ m) ^ k = N ^ (k * m) := fun k => by rw [← pow_mul, mul_comm]
  have h1 : (q + 1) * m - 1 + 1 = (q + 1) * m :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos q) (by omega))
  have hle : q * m + t ≤ (q + 1) * m - 1 := by rw [Nat.succ_mul]; omega
  have hker : (ker Nq).comap (B.submoduleOf A).mkQ =
      (ker N ⊔ range (N ^ ((q + 1) * m - 1))).submoduleOf A := by
    ext ⟨x, hxA⟩
    have hNxK : N x ∈ ker (N ^ m) := mapsTo_ker_pow (Commute.self_pow N m).eq 1 hxA.1
    rw [Submodule.mem_comap, Submodule.mkQ_apply, mem_ker, BottomLayer.map_mk,
      Submodule.Quotient.mk_eq_zero]
    change N x ∈ B ↔ x ∈ ker N ⊔ range (N ^ ((q + 1) * m - 1))
    rw [← comap_range_pow_succ, h1, Submodule.mem_comap]
    exact ⟨fun h => hpow (q + 1) ▸ h.2, fun h => ⟨hNxK, hpow (q + 1) ▸ h⟩⟩
  have hran : (range (Nq ^ t)).comap (B.submoduleOf A).mkQ =
      ((ker (N ^ (m - t)) ⊓ range (N ^ (q * m + t))) ⊔ B).submoduleOf A := by
    ext ⟨x, hxA⟩
    change (∃ z, (Nq ^ t) z = Submodule.Quotient.mk ⟨x, hxA⟩) ↔
      x ∈ (ker (N ^ (m - t)) ⊓ range (N ^ (q * m + t))) ⊔ B
    rw [← map_pow_ker_inf_range N ht.le, ← hpow q]
    refine ⟨fun ⟨z, hz⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨⟨w, hwA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [BottomLayer.map_pow, BottomLayer.map_mk, Submodule.Quotient.eq] at hz
      change (N ^ t) w - x ∈ B at hz
      have hb : x - (N ^ t) w ∈ B := by simpa [neg_sub] using neg_mem hz
      simpa [add_sub_cancel] using
        Submodule.add_mem_sup (show (N ^ t) w ∈ A.map (N ^ t) from ⟨w, hwA, rfl⟩) hb
    · rcases Submodule.mem_sup.mp hx with ⟨_, ⟨w, hwA, rfl⟩, b, hb, rfl⟩
      refine ⟨Submodule.Quotient.mk ⟨w, hwA⟩, ?_⟩
      rw [BottomLayer.map_pow, BottomLayer.map_mk, Submodule.Quotient.eq]
      change (N ^ t) w - ((N ^ t) w + b) ∈ B
      simpa using neg_mem hb
  have hB_le : B ≤ ker N ⊔ range (N ^ ((q + 1) * m - 1)) := by
    have hR' : range (N ^ ((q + 1) * m)) ≤ range (N ^ ((q + 1) * m - 1)) :=
      (iterateRange N).mono (Nat.sub_le ((q + 1) * m) 1)
    exact inf_le_right.trans ((hpow (q + 1) ▸ hR').trans le_sup_right)
  have hK : ker N ≤ ker (N ^ (m - t)) := by
    simpa [pow_one] using (iterateKer N).mono (show 1 ≤ m - t by omega)
  have hR : range (N ^ ((q + 1) * m - 1)) ≤ range (N ^ (q * m + t)) := (iterateRange N).mono hle
  rw [Submodule.comap_inf, hker, hran]
  dsimp only [Submodule.submoduleOf]
  rw [← Submodule.comap_inf, inf_comm, sup_comm _ B, sup_inf_assoc_of_le _ hB_le, sup_comm B,
    inf_comm _ (ker N ⊔ _), Submodule.sup_inf_inf_of_le hK hR]

theorem BottomLayer.map_mk_eq_smul_mk {f : Module.End R M} (hf : f ∘ₗ N = N ∘ₗ f) (k : ℕ)
    {x y : M} (hx : x ∈ ker N ⊓ range (N ^ k)) (hy : y ∈ ker N ⊓ range (N ^ k)) {c : R}
    (h : f x = c • y) :
    BottomLayer.map hf k (Submodule.Quotient.mk ⟨x, hx⟩) = c • Submodule.Quotient.mk ⟨y, hy⟩ := by
  rw [BottomLayer.map_mk, ← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h)

end Functoriality

end Base

end Module.End
