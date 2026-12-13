/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.PrimePowerSymmetric
import ForMathlib.LinearAlgebra.Derivation.CartierHomology
import ForMathlib.LinearAlgebra.End.FreeSubmoduleQuotient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Fixed-vs-Free Permutation Splitting and Regular-Shift Cartier Homology

Ring-level permutation splitting (`Module.Basis.permEnd_isCompl_fixed_free`,
`permFinsuppSubtype_regularShift_isCompl_fixed_free`, `map_compl_fixed_free_of_injective`) and
`w = n` Cartier homology (`cartierHMap_regularShift_bottomLayerEquiv`,
`cartierHMap_unip_self_bottomLayerEquiv`) over any `[CommRing R]` and `IsShearExponent R n`.
-/

open scoped TensorProduct
open Module Module.End GradedAlgebra

local notation "Sym[" R ", " M "]^" k:arg => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k

section FixedFreeSplitting

/-- Over an arbitrary `[Ring R]`, a regularly periodic basis permutation whose non-fixed points
all have minimal period `n` splits `M` into the fixed-point span `F_fix` and an `n`-free
invariant complement `F_free`, with `ker ≤ F_fix ⊔ range` when `2 ≤ n`. -/
theorem Module.Basis.permEnd_isCompl_fixed_free {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (b : Module.Basis ι R M) {σ : Equiv.Perm ι} {n : ℕ}
    (hreg : IsRegularPeriodic R σ) (hper : ∀ i, σ i ≠ i → Function.minimalPeriod σ i = n) :
    let F_fix := Submodule.span R (Set.range (b ∘ (Subtype.val : {i // σ i = i} → ι)))
    let F_free := Submodule.span R (Set.range (b ∘ (Subtype.val : {i // σ i ≠ i} → ι)))
    IsCompl F_fix F_free ∧
      (∀ x ∈ F_free, (b.permEnd σ - 1) x ∈ F_free) ∧
      (∀ hinv : ∀ x ∈ F_free, (b.permEnd σ - 1) x ∈ F_free,
        IsFreeNilpotent ((b.permEnd σ - 1).restrict hinv) n) ∧
      (2 ≤ n → LinearMap.ker (b.permEnd σ - 1) ≤ F_fix ⊔ LinearMap.range (b.permEnd σ - 1)) := by
  intro F_fix F_free
  have hrepr_span : ∀ (Q : ι → Prop) (x : M),
      x ∈ Submodule.span R (Set.range (b ∘ (Subtype.val : {i // Q i} → ι))) →
      ∀ i, ¬ Q i → b.repr x i = 0 := fun Q x hx i hi => by
    refine Submodule.span_induction (p := fun y _ => b.repr y i = 0) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ hy => by simp [hy]) hx
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    change b.repr (b j) i = 0
    rw [b.repr_self, Finsupp.single_eq_of_ne (show i ≠ j from fun h => hi (h.symm ▸ hj))]
  have hcompl : IsCompl F_fix F_free := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ => b.repr.injective (Finsupp.ext fun i => ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr <| b.span_eq ▸ Submodule.span_le.mpr ?_)⟩
    · rw [map_zero, Finsupp.zero_apply]
      by_cases hi : σ i = i
      · exact hrepr_span (fun j => σ j ≠ j) x hx₂ i (not_not.mpr hi)
      · exact hrepr_span (fun j => σ j = j) x hx₁ i hi
    · rintro _ ⟨i, rfl⟩
      by_cases hi : σ i = i
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  let σ_free : Equiv.Perm {i // σ i ≠ i} :=
    { toFun := fun i => ⟨σ i.1, fun h => i.2 (σ.injective h)⟩
      invFun := fun i => ⟨σ.symm i.1, fun h => i.2 (by simpa using congrArg σ h)⟩
      left_inv := fun i => Subtype.ext (σ.symm_apply_apply i.1)
      right_inv := fun i => Subtype.ext (σ.apply_symm_apply i.1) }
  have hpow_free : ∀ (k : ℕ) (i : {i // σ i ≠ i}), ((σ_free ^ k) i).1 = (σ ^ k) i.1 := fun k i => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      exact congrArg σ ih
  have hmin_free : ∀ i : {i // σ i ≠ i},
      Function.minimalPeriod σ_free i = Function.minimalPeriod σ i.1 := fun i =>
    Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun k => by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, Subtype.ext_iff,
        hpow_free]
  have hinv : ∀ x ∈ F_free, (b.permEnd σ - 1) x ∈ F_free :=
    (Submodule.span_le (p := F_free.comap (b.permEnd σ - 1))).mpr <| fun _ ⟨i, hi⟩ => by
      subst hi
      have h1 : b (σ i.1) ∈ F_free := Submodule.subset_span ⟨σ_free i, rfl⟩
      exact F_free.sub_mem (by simpa [b.permEnd_apply] using h1) (Submodule.subset_span ⟨i, rfl⟩)
  let b_free := Module.End.basisSpanRange b (f := (Subtype.val : {i // σ i ≠ i} → ι))
    (fun _ _ => Subtype.ext)
  have hfree : IsFreeNilpotent ((b.permEnd σ - 1).restrict hinv) n := by
    rw [show (b.permEnd σ - 1).restrict hinv = b_free.permEnd σ_free - 1 from
      b_free.ext fun i => Subtype.ext <| by
        simp only [LinearMap.restrict_apply, LinearMap.sub_apply, Module.End.one_eq_id,
          LinearMap.id_apply, b_free.permEnd_apply, Submodule.coe_sub]
        simp [b_free, Module.End.basisSpanRange, σ_free]]
    exact b_free.isFreeNilpotent_permEnd_sub_one
      ⟨fun i => hmin_free i ▸ hreg.pos_minimalPeriod i.1,
        fun i k hk₀ hk => hmin_free i ▸ hreg.choose_eq_zero i.1 k hk₀ (hmin_free i ▸ hk)⟩
      fun i => (hmin_free i).trans (hper i.1 i.2)
  have hfix_ker : ∀ x ∈ F_fix, (b.permEnd σ - 1) x = 0 := fun x hx =>
    LinearMap.mem_ker.mp <| (Submodule.span_le.mpr <| by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      simp [LinearMap.mem_ker, b.permEnd_apply, hj]) hx
  refine ⟨hcompl, hinv, fun _ => hfree, fun hn2 x hx => ?_⟩
  rcases Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ F_fix ⊔ F_free)
    with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hx₂_ker : ⟨x₂, hx₂⟩ ∈ LinearMap.ker ((b.permEnd σ - 1).restrict hinv) :=
    LinearMap.mem_ker.mpr <| Subtype.ext <| by
      have h0 := LinearMap.mem_ker.mp hx
      rw [map_add, hfix_ker x₁ hx₁, zero_add] at h0
      exact h0
  obtain ⟨⟨y, _⟩, hy⟩ : ⟨x₂, hx₂⟩ ∈ LinearMap.range ((b.permEnd σ - 1).restrict hinv) := by
    have hmem := (hfree 1 (by omega)).le (by simpa [pow_one] using hx₂_ker)
    simpa [pow_one] using (LinearMap.iterateRange ((b.permEnd σ - 1).restrict hinv)).mono
      (show 1 ≤ n - 1 by omega) hmem
  exact Submodule.add_mem_sup hx₁ ⟨y, congrArg Subtype.val hy⟩

/-- Shift-invariant monomial basis with a unique constant exponent vector `constFinsupp p c`:
splits `M` into `(R ∙ b ⟨constFinsupp p c, hc⟩)` and a `p`-free invariant complement `F_free`,
with `ker ≤ (R ∙ b ⟨constFinsupp p c, hc⟩) ⊔ range`. -/
theorem permFinsuppSubtype_regularShift_isCompl_fixed_free {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {p c : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) [NeZero p]
    {P : (ZMod p →₀ ℕ) → Prop}
    (hP : ∀ d, P (Finsupp.mapDomain (Equiv.addRight (1 : ZMod p)) d) ↔ P d)
    (b : Module.Basis {d : ZMod p →₀ ℕ // P d} R M)
    (hc : P (constFinsupp p c)) (huniq : ∀ c', P (constFinsupp p c') → c' = c) :
    let σ := permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP
    let F_free := Submodule.span R (Set.range (b ∘ (Subtype.val : {d // σ d ≠ d} → _)))
    IsCompl (R ∙ b ⟨constFinsupp p c, hc⟩) F_free ∧
      (∀ x ∈ F_free, (b.permEnd σ - 1) x ∈ F_free) ∧
      (∀ hinv : ∀ x ∈ F_free, (b.permEnd σ - 1) x ∈ F_free,
        IsFreeNilpotent ((b.permEnd σ - 1).restrict hinv) p) ∧
      LinearMap.ker (b.permEnd σ - 1) ≤
        (R ∙ b ⟨constFinsupp p c, hc⟩) ⊔ LinearMap.range (b.permEnd σ - 1) := by
  intro σ F_free
  have hsplit := b.permEnd_isCompl_fixed_free (σ := σ) (n := p)
    (.of_pow_prime_pow hp hp0 fun _ => ⟨1, by simp [σ, permFinsuppSubtype_addRight_pow]⟩)
    (fun d hd => (Nat.dvd_prime hp).mp (minimalPeriod_dvd_of_pow_apply_eq
        (by rw [permFinsuppSubtype_addRight_pow]; rfl))
      |>.resolve_left fun h1 => hd (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1))
  have hfix : Submodule.span R (Set.range (b ∘ (Subtype.val : {d // σ d = d} → _))) =
      R ∙ b ⟨constFinsupp p c, hc⟩ := by
    refine congrArg (Submodule.span R) (Set.ext fun y => ?_)
    simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨d, hd⟩, hy⟩ => hy ▸ congrArg b (Subtype.ext ?_),
      fun hy => ⟨⟨⟨constFinsupp p c, hc⟩,
        Subtype.ext ((mapDomain_addRight_eq_self_iff _).mpr fun _ => rfl)⟩, hy.symm⟩⟩
    have hcon := (mapDomain_addRight_eq_self_iff d.1).mp (congrArg Subtype.val hd)
    have heq := eq_constFinsupp_of_forall_eq hcon
    rw [heq, huniq (d.1 0) (heq ▸ d.2)]
  rw [hfix] at hsplit
  exact ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2 hp.two_le⟩

/-- Pushing a complement splitting `M = (R ∙ x₀) ⊕ F` with `N_M x₀ = 0` and `n`-free invariant `F`
along an injective intertwiner `i : M →ₗ[R] E` gives `range i = (R ∙ i x₀) ⊔ F.map i` with `F.map i`
`N_E`-invariant and `n`-free. -/
theorem map_compl_fixed_free_of_injective {R M E : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {N_M : Module.End R M} {N_E : Module.End R E}
    {i : M →ₗ[R] E} (hi : Function.Injective i) (hint : i ∘ₗ N_M = N_E ∘ₗ i)
    {x₀ : M} {F : Submodule R M} {n : ℕ}
    (hcompl : IsCompl (R ∙ x₀) F) (hx₀ : N_M x₀ = 0)
    (hinv : ∀ x ∈ F, N_M x ∈ F) (hfree : IsFreeNilpotent (N_M.restrict hinv) n) :
    (∀ y ∈ F.map i, N_E y ∈ F.map i) ∧
      (∀ hinv' : ∀ y ∈ F.map i, N_E y ∈ F.map i, IsFreeNilpotent (N_E.restrict hinv') n) ∧
      i x₀ ∈ LinearMap.ker N_E ∧ (R ∙ i x₀) ⊔ F.map i = LinearMap.range i := by
  have hinv' : ∀ y ∈ F.map i, N_E y ∈ F.map i := fun _ hy =>
    let ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy
    ⟨N_M z, hinv z hz, hzy ▸ LinearMap.congr_fun hint z⟩
  refine ⟨hinv', fun _ => ?_, ?_, ?_⟩
  · exact (isFreeNilpotent_iff_of_equiv (Submodule.equivMapOfInjective i hi F)
      (N := N_M.restrict hinv) (N' := N_E.restrict hinv')
      (LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun hint z.1))).mp hfree
  · exact LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← hint, LinearMap.comp_apply, hx₀, map_zero]
  · rw [← Submodule.map_top i, ← hcompl.codisjoint.eq_top, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton]

end FixedFreeSplitting

namespace TruncatedSymmetricAlgebra

section RegularCartierHomology

/-- Core norm and coordinate identities on `Sym^{n-1}(ZMod n → R) ⊗ (ZMod n → R)` under
`regularShift R n`. -/
private theorem regularShift_tensor_norm_identities (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (hS : IsShearExponent R n) [((truncIdeal R n (ZMod n → R)).restrictScalars R).IsCoideal]
    (d_all : {d : ZMod n →₀ ℕ // d.degree = n}) (hd : d_all.1 = constFinsupp n 1) :
    (∃ x₀ : Sym[R, ZMod n → R]^(n - 1) ⊗[R] (ZMod n → R),
      symMulVec R n (ZMod n → R) x₀ =
        SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod n)) n d_all ∧
      (TensorProduct.map (SymmetricAlgebra.mapDeg R (regularShift R n) (n - 1))
        (regularShift R n) - 1) x₀ ∈ LinearMap.ker (symMulVec R n (ZMod n → R)) ∧
      ((TensorProduct.map (SymmetricAlgebra.mapDeg R (regularShift R n) (n - 1))
        (regularShift R n) - 1) ^ (n - 1)) x₀ =
        truncCodiff R n (ZMod n → R) hS.two_le (mkDeg R n (ZMod n → R) n
          (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod n)) n d_all))) ∧
    (∀ (r : R) (y : Sym[R, ZMod n → R]^(n - 1) ⊗[R] (ZMod n → R)),
      symMulVec R n (ZMod n → R) y = 0 →
      ((TensorProduct.map (SymmetricAlgebra.mapDeg R (regularShift R n) (n - 1))
        (regularShift R n) - 1) ^ (n - 1)) y =
        r • truncCodiff R n (ZMod n → R) hS.two_le (mkDeg R n (ZMod n → R) n
          (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod n)) n d_all)) → r = 0) := by
  let V := ZMod n → R
  let b₀ := Pi.basisFun R (ZMod n)
  let g := regularShift R n
  let B_prev := SymmetricAlgebra.monomialBasis R b₀ (n - 1)
  let B_n := SymmetricAlgebra.monomialBasis R b₀ n
  let B_ten := B_prev.tensorProduct b₀
  let d_sub : ZMod n → {d : ZMod n →₀ ℕ // d.degree = n - 1} := fun a =>
    ⟨constFinsupp n 1 - Finsupp.single a 1, by
      rw [Finsupp.degree_sub_single (by simp), degree_constFinsupp, mul_one]⟩
  let d₀ := d_sub 0
  let T_ten := TensorProduct.map (SymmetricAlgebra.mapDeg R g (n - 1)) g
  let N_ten := T_ten - 1
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hS.two_le
  have hadd_pow : ∀ k : ℕ, (Equiv.addRight (1 : ZMod n)) ^ k = Equiv.addRight (k : ZMod n) :=
    Nat.rec (by ext; simp) fun k ih => by
      ext a
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [Nat.cast_succ, add_assoc]
  have hmap_sub : ∀ a : ZMod n,
      Finsupp.mapDomain (Equiv.addRight a) d₀.1 = (d_sub a).1 := fun a => by
    ext c
    rw [Finsupp.mapDomain_equiv_apply]
    simp only [d₀, d_sub, Equiv.addRight_symm, Equiv.coe_addRight, Finsupp.tsub_apply,
      constFinsupp_apply, Finsupp.single_apply]
    have hiff : (0 : ZMod n) = c + -a ↔ a = c :=
      ⟨fun h => (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.symm)).symm, fun h => by simp [h]⟩
    simp [hiff]
  have hT_pow : ∀ (k : ℕ) (d : {d : ZMod n →₀ ℕ // d.degree = n - 1}) (a : ZMod n),
      (T_ten ^ k) (B_ten (d, a)) =
        B_ten (⟨Finsupp.mapDomain (Equiv.addRight (k : ZMod n)) d.1,
          (finsupp_degree_mapDomain_equiv _ d.1).trans d.2⟩, a + (k : ZMod n)) := fun k d a => by
    have hpow_map : T_ten ^ k =
        TensorProduct.map (SymmetricAlgebra.mapDeg R g (n - 1) ^ k) (g ^ k) :=
      Nat.rec TensorProduct.map_id.symm (fun k ih => by
        rw [pow_succ, pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          Module.End.mul_eq_comp, TensorProduct.map_comp]) k
    rw [hpow_map, Basis.tensorProduct_apply, TensorProduct.map_tmul]
    have hleft : (SymmetricAlgebra.mapDeg R g (n - 1) ^ k) (B_prev d) =
        B_prev ⟨Finsupp.mapDomain (Equiv.addRight (k : ZMod n)) d.1,
          (finsupp_degree_mapDomain_equiv _ d.1).trans d.2⟩ := by
      rw [show g = b₀.permEnd (Equiv.addRight 1) from rfl, SymmetricAlgebra.mapDeg_permEnd,
        Basis.permEnd_pow, Basis.permEnd_apply]
      exact congrArg B_prev (Subtype.ext <| by rw [permFinsuppSubtype_pow_val, hadd_pow])
    have hright : (g ^ k) (b₀ a) = b₀ (a + (k : ZMod n)) := by
      rw [show g = b₀.permEnd (Equiv.addRight 1) from rfl, Basis.permEnd_pow, Basis.permEnd_apply,
        hadd_pow]
      rfl
    rw [hleft, hright, Basis.tensorProduct_apply]
  have hN_pow_apply : ∀ (d : {d : ZMod n →₀ ℕ // d.degree = n - 1}) (a : ZMod n),
      (N_ten ^ (n - 1)) (B_ten (d, a)) =
        ∑ c : ZMod n, B_ten (⟨Finsupp.mapDomain (Equiv.addRight c) d.1,
          (finsupp_degree_mapDomain_equiv _ d.1).trans d.2⟩, a + c) := fun d a => by
    rw [sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero T_ten hn1
        (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero (hS.choose_eq_zero hk₀ hk)),
      LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv ⟨fun i : Fin n => (i.val : ZMod n), fun c => ⟨c.val, ZMod.val_lt c⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun c => ZMod.natCast_zmod_val c⟩ _ _
      fun i => hT_pow i.val d a
  have hmul_ten : ∀ (d : {d : ZMod n →₀ ℕ // d.degree = n - 1}) (a : ZMod n),
      symMulVec R n V (B_ten (d, a)) = B_n ⟨d.1 + Finsupp.single a 1, by
        change (d.1 + Finsupp.single a 1).sum (fun _ v => v) = n
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        change d.1.degree + 1 = n
        rw [d.2, Nat.sub_add_cancel hn1]⟩ := fun d a => Subtype.ext <| by
    rw [Basis.tensorProduct_apply, coe_symMulVec_tmul R V hn1,
      SymmetricAlgebra.coe_monomialBasis_eq_basisMonomials,
      SymmetricAlgebra.coe_monomialBasis_eq_basisMonomials, mul_comm,
      SymmetricAlgebra.ι_mul_basisMonomials]
  have hmul_x₀ : symMulVec R n V (B_ten (d₀, 0)) = B_n d_all :=
    (hmul_ten d₀ 0).trans <| congrArg B_n <| Subtype.ext <| by
      rw [hd]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by simp))
  have hfix_m : SymmetricAlgebra.mapDeg R g n (B_n d_all) = B_n d_all := by
    rw [show g = b₀.permEnd (Equiv.addRight 1) from rfl, SymmetricAlgebra.mapDeg_permEnd,
      Basis.permEnd_apply]
    exact congrArg B_n (Subtype.ext ((mapDomain_addRight_eq_self_iff _).mpr fun _ => by simp [hd]))
  have hNx₀_ker : N_ten (B_ten (d₀, 0)) ∈ LinearMap.ker (symMulVec R n V) :=
    LinearMap.mem_ker.mpr <| by
      rw [LinearMap.sub_apply, _root_.map_sub, Module.End.one_eq_id, LinearMap.id_apply,
        ← LinearMap.comp_apply (f := symMulVec R n V), ← symMulVec_naturality R n g hn1,
        LinearMap.comp_apply, hmul_x₀, hfix_m, sub_self]
  have hcod_eq : truncCodiff R n V hS.two_le (mkDeg R n V n (B_n d_all)) =
      ∑ a : ZMod n, B_ten (d_sub a, a) := by
    rw [truncCodiff_mkDeg_monomialBasis R b₀ hS.two_le d_all]
    exact Fintype.sum_equiv ⟨fun i : d_all.1.support => i.1, fun a => ⟨a, by simp [hd]⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun i => by
      simp [hd, d_sub, B_ten, B_prev, Basis.tensorProduct_apply]
  have hN_x₀ : (N_ten ^ (n - 1)) (B_ten (d₀, 0)) =
      truncCodiff R n V hS.two_le (mkDeg R n V n (B_n d_all)) := by
    rw [hN_pow_apply, hcod_eq]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg B_ten <| Prod.ext (Subtype.ext (hmap_sub a)) (zero_add a)
  have hcoord_eq : B_ten.coord (d₀, 0) ∘ₗ (N_ten ^ (n - 1)) =
      B_n.coord d_all ∘ₗ symMulVec R n V := B_ten.ext fun ⟨d, a⟩ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hN_pow_apply, hmul_ten, _root_.map_sum,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Finset.sum_eq_single (-a)]
    · simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
        Subtype.ext_iff, add_neg_cancel, and_true]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have hd' : d.1 = (d_sub a).1 := by
          have := congrArg (Finsupp.mapDomain (Equiv.addRight a)) h
          rw [← Finsupp.mapDomain_comp, hmap_sub] at this
          simpa [Function.comp_def] using this
        rw [hd', hd]
        exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by simp))
      · have hd' : d.1 = (d_sub a).1 := by
          change d.1 = constFinsupp n 1 - Finsupp.single a 1
          rw [← hd, ← h, add_tsub_cancel_right]
        rw [hd', ← hmap_sub, ← Finsupp.mapDomain_comp]
        simp [Function.comp_def]
    · intro c _ hca
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun heq => hca (eq_neg_of_add_eq_zero_right (Prod.mk.inj heq).2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨⟨B_ten (d₀, 0), hmul_x₀, hNx₀_ker, hN_x₀⟩, fun r y hy hNy => ?_⟩
  have hcoord_cod : B_ten.coord (d₀, 0)
      (truncCodiff R n V hS.two_le (mkDeg R n V n (B_n d_all))) = 1 := by
    rw [hcod_eq, _root_.map_sum, Finset.sum_eq_single_of_mem (0 : ZMod n) (Finset.mem_univ _)]
    · simp [d₀, Basis.coord_apply, Basis.repr_self]
    · intro a _ ha
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun h => ha (Prod.mk.inj h).2.symm
  have h0 := congrArg (B_ten.coord (d₀, 0)) hNy
  rw [← LinearMap.comp_apply, hcoord_eq, LinearMap.comp_apply, hy, _root_.map_zero,
    map_smul, hcoord_cod, smul_eq_mul, mul_one] at h0
  exact h0.symm

/-- Nilpotency, lower-layer vanishing, socle generation, and `range (N ^ (n - 1))`-disjointness
for the `regularShift R n` action on `ker (symMulVec R n (ZMod n → R))`. -/
private theorem regularShift_cartier_ker_props (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (hS : IsShearExponent R n) (hp : n.Prime)
    [((truncIdeal R n (ZMod n → R)).restrictScalars R).IsCoideal]
    (N_ker : Module.End R ↥(LinearMap.ker (symMulVec R n (ZMod n → R))))
    (hN_eq : (LinearMap.ker (symMulVec R n (ZMod n → R))).subtype ∘ₗ N_ker =
      (TensorProduct.map (SymmetricAlgebra.mapDeg R (regularShift R n) (n - 1))
        (regularShift R n) - 1) ∘ₗ (LinearMap.ker (symMulVec R n (ZMod n → R))).subtype)
    (u : ↥(LinearMap.ker (symMulVec R n (ZMod n → R))))
    (hu : u.1 = truncCodiff R n (ZMod n → R) hS.two_le (mkDeg R n (ZMod n → R) n
      (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod n)) n
        ⟨constFinsupp n 1, (degree_constFinsupp n 1).trans (mul_one n)⟩))) :
    N_ker ^ n = 0 ∧ (∀ j < n - 2, Subsingleton (BottomLayer N_ker j)) ∧
      LinearMap.ker N_ker ⊓ LinearMap.range (N_ker ^ (n - 2)) ≤
        (R ∙ u) ⊔ LinearMap.range (N_ker ^ (n - 1)) ∧
      (∀ r : R, r • u ∈ LinearMap.range (N_ker ^ (n - 1)) → r = 0) := by
  let V := ZMod n → R
  let b₀ := Pi.basisFun R (ZMod n)
  let g := regularShift R n
  let B_n := SymmetricAlgebra.monomialBasis R b₀ n
  let d_all : {d : ZMod n →₀ ℕ // d.degree = n} :=
    ⟨constFinsupp n 1, (degree_constFinsupp n 1).trans (mul_one n)⟩
  let N_ten := TensorProduct.map (SymmetricAlgebra.mapDeg R g (n - 1)) g - 1
  let N_sym := SymmetricAlgebra.mapDeg R g n - 1
  have hFree_ten : IsFreeNilpotent N_ten n :=
    isFreeNilpotent_tensorMap_regularShift_sub_one (fun _ => hS.choose_eq_zero) <| by
      rw [show g = b₀.permEnd (Equiv.addRight 1) from rfl, SymmetricAlgebra.mapDeg_permEnd,
        Basis.permEnd_pow, permFinsuppSubtype_addRight_pow, Basis.permEnd_one]
  have hmul_int : symMulVec R n V ∘ₗ N_ten = N_sym ∘ₗ symMulVec R n V := by
    simp only [N_ten, N_sym, LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp]
    exact congrArg (· - symMulVec R n V)
      (symMulVec_naturality R n g (Nat.le_of_succ_le hS.two_le)).symm
  let S_sym : ShortExact N_ker N_ten N_sym :=
    ⟨(LinearMap.ker (symMulVec R n V)).subtype, symMulVec R n V, Subtype.val_injective,
      symMulVec_surjective R V (Nat.le_of_succ_le hS.two_le),
      LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm, hN_eq, hmul_int⟩
  have hpow_ker : ∀ m (z : ↥(LinearMap.ker (symMulVec R n V))),
      ((N_ker ^ m) z).1 = (N_ten ^ m) z.1 :=
    fun m z => LinearMap.congr_fun (comp_pow_eq_pow_comp S_sym.intertwine_i m) z
  obtain ⟨⟨x₀, hmul_x₀, hNx₀_ker, hN_x₀⟩, hdisj_raw⟩ :=
    regularShift_tensor_norm_identities R hS d_all rfl
  have hker_sym : LinearMap.ker N_sym ≤ (R ∙ B_n d_all) ⊔ LinearMap.range N_sym := by
    have h := (permFinsuppSubtype_regularShift_isCompl_fixed_free hp hS.natCast_eq_zero
      (degree_invariant_mapDomain _ n) B_n d_all.2
      fun c' hc' => Nat.eq_of_mul_eq_mul_left hp.pos
        ((degree_constFinsupp n c').symm.trans (hc'.trans (mul_one n).symm))).2.2.2
    rwa [← SymmetricAlgebra.mapDeg_permEnd] at h
  refine ⟨S_sym.pow_eq_zero_left hFree_ten.pow_eq_zero, fun j hj =>
      have := symmetricAlgebra_mapDeg_regularShift_subsingleton_bottomLayer hp hS.natCast_eq_zero
        n (k := n - 2 - j) (by omega) (by omega)
      (S_sym.hellerEquiv hFree_ten (by omega : j < n - 1)).symm.toEquiv.subsingleton,
    ?_, fun r ⟨y, hy⟩ => hdisj_raw r y.1 (LinearMap.mem_ker.mp y.2) <|
      hu ▸ (hpow_ker (n - 1) y).symm.trans (congrArg Subtype.val hy)⟩
  have hn2 := hS.two_le
  have h := S_sym.ker_inf_range_le_span_sup_range_of_isFreeNilpotent hFree_ten (k := n - 2)
    (by omega) (x := x₀) (a := ⟨N_ten x₀, hNx₀_ker⟩)
    (by simp [Module.End.one_eq_id]) rfl (by
      simpa [Module.End.one_eq_id, S_sym] using hmul_x₀.symm ▸ hker_sym)
  have hau : (N_ker ^ (n - 2)) ⟨N_ten x₀, hNx₀_ker⟩ = u := Subtype.ext <| by
    rw [hpow_ker, ← Module.End.mul_apply, ← pow_succ, show n - 2 + 1 = n - 1 by omega, hu]
    exact hN_x₀
  exact h.trans_eq (congrArg₂ (· ⊔ ·) (congrArg (R ∙ ·) hau)
    (congrArg (fun m => LinearMap.range (N_ker ^ m)) (by omega)))

/-- Existence of the fixed-plus-free splitting `(R ∙ u) ⊔ F = range (truncCodiff)` inside
`ker (symMulVec R n (ZMod n → R))` under `regularShift R n`. -/
private theorem regularShift_truncCodiff_splitting (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (hS : IsShearExponent R n) (hp : n.Prime)
    [((truncIdeal R n (ZMod n → R)).restrictScalars R).IsCoideal]
    (N_ker : Module.End R ↥(LinearMap.ker (symMulVec R n (ZMod n → R))))
    (hN_eq : (LinearMap.ker (symMulVec R n (ZMod n → R))).subtype ∘ₗ N_ker =
      (TensorProduct.map (SymmetricAlgebra.mapDeg R (regularShift R n) (n - 1))
        (regularShift R n) - 1) ∘ₗ (LinearMap.ker (symMulVec R n (ZMod n → R))).subtype) :
    ∃ (u : ↥(LinearMap.ker (symMulVec R n (ZMod n → R))))
      (F : Submodule R ↥(LinearMap.ker (symMulVec R n (ZMod n → R))))
      (hinv : ∀ x ∈ F, N_ker x ∈ F),
      u.1 = truncCodiff R n (ZMod n → R) hS.two_le (mkDeg R n (ZMod n → R) n
        (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod n)) n
          ⟨constFinsupp n 1, (degree_constFinsupp n 1).trans (mul_one n)⟩)) ∧
      IsFreeNilpotent (R := R) (M := ↥F) (N_ker.restrict hinv) n ∧ u ∈ LinearMap.ker N_ker ∧
      (R ∙ u) ⊔ F = (LinearMap.range (truncCodiff R n (ZMod n → R) hS.two_le)).submoduleOf
        (LinearMap.ker (symMulVec R n (ZMod n → R))) := by
  let V := ZMod n → R
  let b₀ := Pi.basisFun R (ZMod n)
  let g := regularShift R n
  let d_all_tr : {d : ZMod n →₀ ℕ // d.degree = n ∧ ∀ i, d i < n} :=
    ⟨constFinsupp n 1, (degree_constFinsupp n 1).trans (mul_one n),
      fun _ => by simpa using hp.one_lt⟩
  let σ_tr := permFinsuppSubtype (Equiv.addRight (1 : ZMod n))
    (fun d => d.degree = n ∧ ∀ i, d i < n) (trunc_invariant_mapDomain (Equiv.addRight 1) n n)
  refine (fun B_tr
      (hB_tr : B_tr = monomialBasis R b₀ hS.ne_zero (fun _ => hS.choose_eq_zero) n) => ?_) _ rfl
  let S_H := codiffShortExact R hS g (symMulVec R n V) (symMulVec_comp_truncCodiff R V hS)
    (symMulVec_naturality R n g (Nat.le_of_succ_le hS.two_le))
  have hN_tr_eq : mapDeg R n g n - 1 = B_tr.permEnd σ_tr - 1 := by
    rw [hB_tr]
    exact congrArg (· - 1)
      (mapDeg_permEnd R b₀ hS.ne_zero (fun _ => hS.choose_eq_zero) (Equiv.addRight 1) n)
  have hi_perm : S_H.i ∘ₗ (B_tr.permEnd σ_tr - 1) = N_ker ∘ₗ S_H.i :=
    (congrArg S_H.i.comp hN_tr_eq.symm).trans <|
      S_H.intertwine_i.trans (LinearMap.ext fun _ => Subtype.ext (LinearMap.congr_fun hN_eq _).symm)
  have hfixed : (B_tr.permEnd σ_tr - 1) (B_tr d_all_tr) = 0 :=
    (LinearMap.congr_fun hN_tr_eq.symm _).trans <| by
      rw [hB_tr]
      exact sub_eq_zero.mpr <| truncatedSymmetricAlgebra_mapDeg_regularShift_fixedMonomial
        hS.ne_zero (fun _ => hS.choose_eq_zero) (mul_one n).symm hp.one_lt
  have hsplit_tr := permFinsuppSubtype_regularShift_isCompl_fixed_free hp hS.natCast_eq_zero
    (trunc_invariant_mapDomain _ n n) B_tr d_all_tr.2
    fun c' hc' => Nat.eq_of_mul_eq_mul_left hp.pos
      ((degree_constFinsupp n c').symm.trans (hc'.1.trans (mul_one n).symm))
  have hpush := map_compl_fixed_free_of_injective S_H.injective_i hi_perm hsplit_tr.1 hfixed
    hsplit_tr.2.1 (hsplit_tr.2.2.1 hsplit_tr.2.1)
  exact ⟨S_H.i (B_tr d_all_tr), _, hpush.1, by
      rw [hB_tr]
      exact congrArg (truncCodiff R n V hS.two_le) (monomialBasis_apply _ _ _ _ _ _),
    hpush.2.1 hpush.1, hpush.2.2.1,
    hpush.2.2.2.trans ((LinearMap.exact_iff.mp S_H.exact).symm.trans (Submodule.ker_mkQ _))⟩

/-- Ring-level regular-shift Cartier homology (`w = n`, arbitrary `[CommRing R]` and
`IsShearExponent R n`, uniformly covering `n = 2` and `3 ≤ n`). -/
noncomputable def cartierHMap_regularShift_bottomLayerEquiv (R : Type*) [CommRing R] {n : ℕ}
    [NeZero n] (hS : IsShearExponent R n)
    [((truncIdeal R n (ZMod n → R)).restrictScalars R).IsCoideal] {k : ℕ} (hk : k < n - 1) :
    BottomLayer (cartierHMap R hS (regularShift R n) - 1) k ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (n - 2)) k :=
  if hp : n.Prime then
    let V := ZMod n → R
    let g := regularShift R n
    Classical.choice <| (fun N_ker (hN_ker : N_ker = tensorKerEnd R g (symMulVec R n V)
          (symMulVec_naturality R n g (Nat.le_of_succ_le hS.two_le))) =>
      let S_H := codiffShortExact R hS g (symMulVec R n V) (symMulVec_comp_truncCodiff R V hS)
        (symMulVec_naturality R n g (Nat.le_of_succ_le hS.two_le))
      have hN_eq : (LinearMap.ker (symMulVec R n V)).subtype ∘ₗ N_ker =
          (TensorProduct.map (SymmetricAlgebra.mapDeg R g (n - 1)) g - 1) ∘ₗ
            (LinearMap.ker (symMulVec R n V)).subtype := by
        rw [hN_ker]
        exact LinearMap.ext fun _ => rfl
      have hint_q : Submodule.mkQ _ ∘ₗ N_ker = (cartierHMap R hS g - 1) ∘ₗ Submodule.mkQ _ := by
        rw [hN_ker]
        exact S_H.intertwine_q
      (regularShift_truncCodiff_splitting R hS hp N_ker hN_eq).elim fun u hu =>
        hu.elim fun F hF => hF.elim fun hinv h =>
          have hker := regularShift_cartier_ker_props R hS hp N_ker hN_eq u h.1
          ⟨(BottomLayer.equiv (Submodule.quotEquivOfEq _ _ h.2.2.2.symm)
            (LinearMap.ext fun w => Submodule.Quotient.induction_on _ w fun z =>
              (congrArg (Submodule.quotEquivOfEq _ _ h.2.2.2.symm)
                (LinearMap.congr_fun hint_q z).symm).trans
                (Submodule.quotEquivOfEq_mk _ _ _ _))
            k).trans (bottomLayerQuotSupEquivShiftOfIsFreeNilpotent hS.two_le hker.1 hinv h.2.1
              h.2.2.1 hker.2.1 hker.2.2.1 hker.2.2.2 hk)⟩) _ rfl
  else
    have := hS.subsingleton_of_not_prime hp
    @LinearEquiv.ofSubsingleton R _ _ _ _ _ _ _ (Module.subsingleton R _) (Module.subsingleton R _)

/-- Ring-level `w = n` unipotent Cartier homology over an arbitrary `[CommRing R]` and
`IsShearExponent R n`, obtained by conjugating `cartierHMap_regularShift_bottomLayerEquiv`
along `regularShiftEquivJordanBlock`. -/
noncomputable def cartierHMap_unip_self_bottomLayerEquiv (R : Type*) [CommRing R] {n : ℕ}
    (hS : IsShearExponent R n)
    [((truncIdeal R n (Fin n → R)).restrictScalars R).IsCoideal] {k : ℕ} (hk : k < n - 1) :
    BottomLayer (cartierHMap R hS (JordanBlock.unip R n) - 1) k ≃ₗ[R]
      BottomLayer (JordanBlock.shift R (n - 2)) k := by
  have : NeZero n := ⟨hS.ne_zero⟩
  have := hS.isCoideal_truncIdeal (ZMod n → R)
  let e := regularShiftEquivJordanBlock R n fun _ => hS.choose_eq_zero
  let eH := cartierHEquiv R hS e
  exact (BottomLayer.equiv eH
      (cartierHEquiv_intertwine R hS e
        (regularShiftEquivJordanBlock_intertwine_unip R n fun _ => hS.choose_eq_zero)) k).trans
    (cartierHMap_regularShift_bottomLayerEquiv R hS hk)

end RegularCartierHomology

end TruncatedSymmetricAlgebra
