/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.LayerSplit
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Free Nilpotent Endomorphisms, Local Heller Shift, and Free Resolutions

Purely algebraic homological layer theory of nilpotent endomorphisms over `[Ring R]`:
`IsFreeNilpotent`, `SemilinearRetract`, `ShortExact`, subtraction-free local Heller shift
`hellerTopEquivOfKerLeRange` / `hellerEquivOfKerLeRange`, and `FreeResolution`.
-/

namespace Module.End

open LinearMap
open scoped DirectSum

universe u v

/-- A semilinear retraction from `(M, N)` into `(M', N')`: intertwining maps `i, r` with
`r ∘ₛₗ i = LinearMap.id`. -/
structure SemilinearRetract {R R' M M' : Type*} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomCompTriple σ σ' (RingHom.id R)]
    (N : Module.End R M) (N' : Module.End R' M') where
  i : M →ₛₗ[σ] M'
  r : M' →ₛₗ[σ'] M
  intertwine_i : i ∘ₛₗ N = N' ∘ₛₗ i
  intertwine_r : r ∘ₛₗ N' = N ∘ₛₗ r
  retract : r ∘ₛₗ i = LinearMap.id

section FreeNilpotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `N ^ 0 = 0` in `Module.End R M`, then `M` is a subsingleton. -/
theorem subsingleton_of_pow_zero_eq_zero {N : Module.End R M} (h : N ^ 0 = 0) : Subsingleton M :=
  ⟨fun a b => (by simpa [Module.End.one_eq_id] using LinearMap.congr_fun h a : a = 0).trans
    (by simpa [Module.End.one_eq_id] using LinearMap.congr_fun h b : b = 0).symm⟩

/-- Bottom-layer vanishing below `m` forces `ker N ≤ range (N ^ m)`. -/
theorem ker_le_range_pow_of_subsingleton_bottomLayer (N : Module.End R M) {m : ℕ}
    (h : ∀ k < m, Subsingleton (BottomLayer N k)) : ker N ≤ range (N ^ m) := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    intro x hx
    exact (BottomLayer.subsingleton_iff N m).mp (h m (Nat.lt_succ_self m))
      ⟨hx, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) hx⟩

/-- An endomorphism `N` is `n`-free nilpotent when `ker (N ^ k) = range (N ^ (n - k))`
for all `k ≤ n`. -/
def IsFreeNilpotent (N : Module.End R M) (n : ℕ) : Prop :=
  ∀ k ≤ n, ker (N ^ k) = range (N ^ (n - k))

theorem IsFreeNilpotent.ker_pow_eq_range_pow {N : Module.End R M} {n k : ℕ}
    (h : IsFreeNilpotent N n) (hk : k ≤ n) : ker (N ^ k) = range (N ^ (n - k)) := h k hk

theorem IsFreeNilpotent.pow_eq_zero {N : Module.End R M} {n : ℕ}
    (h : IsFreeNilpotent N n) : N ^ n = 0 := by
  have hk := h n le_rfl
  rw [Nat.sub_self, pow_zero, Module.End.one_eq_id, range_id] at hk
  exact ker_eq_top.mp hk

/-- Characterization of `IsFreeNilpotent N n` via `N ^ n = 0` and `ker N ≤ range (N ^ (n - 1))`. -/
theorem isFreeNilpotent_iff_pow_and_ker_le_range (N : Module.End R M) (n : ℕ) :
    IsFreeNilpotent N n ↔ N ^ n = 0 ∧ ker N ≤ range (N ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun h => ⟨h.pow_eq_zero, by simp [Module.End.one_eq_id]⟩, fun ⟨h0, _⟩ _ _ => ?_⟩
    have := subsingleton_of_pow_zero_eq_zero h0
    exact Subsingleton.elim _ _
  · refine ⟨fun h => ⟨h.pow_eq_zero, by simpa [pow_one] using (h 1 hn).le⟩,
      fun ⟨hpow, hker⟩ k hk => le_antisymm ?_ ?_⟩
    · induction k with
      | zero => simp [Module.End.one_eq_id]
      | succ k ih =>
        intro x hx
        obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hk)
          (by simpa [pow_succ, Module.End.mul_apply] using hx)
        rw [show n - k = n - (k + 1) + 1 by omega, pow_succ', Module.End.mul_apply] at hy
        have hd : x - (N ^ (n - (k + 1))) y ∈ ker N := by rw [mem_ker, map_sub, hy, sub_self]
        simpa [sub_add_cancel] using add_mem
          ((iterateRange N).mono (show n - (k + 1) ≤ n - 1 by omega) (hker hd)) ⟨y, rfl⟩
    · rintro _ ⟨y, rfl⟩
      rw [mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hpow, zero_apply]

/-- Characterization of `IsFreeNilpotent N n` via `N ^ n = 0` and bottom-layer vanishing. -/
theorem isFreeNilpotent_iff_subsingleton_bottomLayer (N : Module.End R M) (n : ℕ) :
    IsFreeNilpotent N n ↔ N ^ n = 0 ∧ ∀ k < n - 1, Subsingleton (BottomLayer N k) := by
  rw [isFreeNilpotent_iff_pow_and_ker_le_range]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, ker_le_range_pow_of_subsingleton_bottomLayer N⟩
  rw [BottomLayer.subsingleton_iff]
  exact inf_le_left.trans (h.trans ((iterateRange N).mono (by omega)))

/-- Dual cosocle characterization of `IsFreeNilpotent N n` via `N ^ n = 0` and
`ker (N ^ (n - 1)) ≤ range N`. -/
theorem isFreeNilpotent_iff_pow_and_ker_pow_le_range (N : Module.End R M) (n : ℕ) :
    IsFreeNilpotent N n ↔ N ^ n = 0 ∧ ker (N ^ (n - 1)) ≤ range N := by
  rw [isFreeNilpotent_iff_subsingleton_bottomLayer]
  refine and_congr_right fun hpow => ⟨fun h => ?_, fun h k hk => ?_⟩
  · rcases lt_or_ge n 2 with hn | hn
    · simp [show n - 1 = 0 by omega, Module.End.one_eq_id]
    · have hf := (isFreeNilpotent_iff_subsingleton_bottomLayer N n).mpr ⟨hpow, h⟩
      simpa [show n - (n - 1) = 1 by omega] using (hf (n - 1) (Nat.sub_le n 1)).le
  · rw [← (BottomLayer.shiftEquiv N k).toEquiv.subsingleton_congr,
      Submodule.subquotient_subsingleton_iff]
    exact fun x hx => Submodule.mem_sup_right ⟨h ((iterateKer N).mono (by omega) hx), hx⟩

theorem IsFreeNilpotent.of_subsingleton [Subsingleton M] (N : Module.End R M) (n : ℕ) :
    IsFreeNilpotent N n := fun _ _ => Subsingleton.elim _ _

theorem IsFreeNilpotent.zero_one : IsFreeNilpotent (0 : Module.End R M) 1 :=
  (isFreeNilpotent_iff_subsingleton_bottomLayer 0 1).mpr
    ⟨pow_one 0, fun _ hk => absurd hk (by omega)⟩

/-- `IsFreeNilpotent` descends along any `SemilinearRetract`. -/
theorem IsFreeNilpotent.of_retract {R' M' : Type*} [Ring R'] [AddCommGroup M'] [Module R' M']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomCompTriple σ σ' (RingHom.id R)]
    {N : Module.End R M} {N' : Module.End R' M'} {n : ℕ}
    (ret : SemilinearRetract (σ := σ) (σ' := σ') N N')
    (hN' : IsFreeNilpotent N' n) : IsFreeNilpotent N n := by
  rw [isFreeNilpotent_iff_subsingleton_bottomLayer] at hN' ⊢
  refine ⟨LinearMap.ext fun x => ?_, fun k hk => ?_⟩
  · have h3 : ret.r (ret.i ((N ^ n) x)) = (N ^ n) x := LinearMap.congr_fun ret.retract ((N ^ n) x)
    simpa [hN'.1, h3] using
      congrArg ret.r (LinearMap.congr_fun (comp_pow_eq_pow_comp ret.intertwine_i n) x)
  · have hsub' : Subsingleton (Layer N' 0 k) :=
      (Layer.equivBottomLayer N' k).toEquiv.subsingleton_congr.mpr (hN'.2 k hk)
    have hinj : Function.Injective (Layer.map ret.intertwine_i 0 k) :=
      Function.LeftInverse.injective fun z => LinearMap.congr_fun
        (Layer.map_comp_eq_id_of_retract ret.intertwine_i ret.intertwine_r ret.retract 0 k) z
    exact (Layer.equivBottomLayer N k).toEquiv.subsingleton_congr.mp hinj.subsingleton

/-- `IsFreeNilpotent` is invariant under intertwining semilinear equivalences. -/
theorem isFreeNilpotent_iff_of_equiv {R' M' : Type*} [Ring R'] [AddCommGroup M'] [Module R' M']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {N : Module.End R M} {N' : Module.End R' M'} {n : ℕ}
    (e : M ≃ₛₗ[σ] M') (he : e.toLinearMap ∘ₛₗ N = N' ∘ₛₗ e.toLinearMap) :
    IsFreeNilpotent N n ↔ IsFreeNilpotent N' n :=
  ⟨fun h => h.of_retract ⟨e.symm.toLinearMap, e.toLinearMap,
      symm_comp_eq_comp_symm he, he, by ext; simp⟩,
   fun h => h.of_retract ⟨e.toLinearMap, e.symm.toLinearMap,
      he, symm_comp_eq_comp_symm he, by ext; simp⟩⟩

section IndexedFree

variable {ι : Type*} {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]

/-- Characterization of `IsFreeNilpotent` on a module admitting a jointly-injective family of
intertwining retractions whose `0`-th layers detect vanishing. -/
theorem isFreeNilpotent_iff_forall_of_retracts {N : Module.End R M} {N_i : ∀ i, Module.End R (F i)}
    {n : ℕ} (ret : ∀ i, SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R) (N_i i) N)
    (hjoint : ∀ x : M, (∀ i, (ret i).r x = 0) → x = 0)
    (hlayer : ∀ k < n - 1, (∀ i, Subsingleton (Layer (N_i i) 0 k)) → Subsingleton (Layer N 0 k)) :
    IsFreeNilpotent N n ↔ ∀ i, IsFreeNilpotent (N_i i) n := by
  refine ⟨fun h i => h.of_retract (ret i), fun h => ?_⟩
  rw [isFreeNilpotent_iff_subsingleton_bottomLayer]
  refine ⟨LinearMap.ext fun v => hjoint _ fun i => ?_, fun k hk => ?_⟩
  · simpa [(h i).pow_eq_zero] using
      LinearMap.congr_fun (comp_pow_eq_pow_comp (ret i).intertwine_r n) v
  · exact (Layer.equivBottomLayer N k).toEquiv.subsingleton_congr.mp
      (hlayer k hk fun i => (Layer.equivBottomLayer (N_i i) k).toEquiv.subsingleton_congr.mpr
        (((isFreeNilpotent_iff_subsingleton_bottomLayer _ _).mp (h i)).2 k hk))

theorem isFreeNilpotent_directSum_iff (N : ∀ i, Module.End R (F i)) (n : ℕ) :
    IsFreeNilpotent (DirectSum.lmap N) n ↔ ∀ i, IsFreeNilpotent (N i) n := by
  classical
  exact isFreeNilpotent_iff_forall_of_retracts
    (fun i => ⟨DirectSum.lof R ι F i, DirectSum.component R ι F i, by ext v; simp,
      LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component], by ext v; simp⟩)
    (fun x hx => DFinsupp.ext fun i => by simpa [← DirectSum.apply_eq_component] using hx i)
    fun k _ hs => (Layer.directSumEquiv N 0 k).toEquiv.subsingleton_congr.mpr
      ⟨fun a b => DFinsupp.ext fun i => (hs i).elim (a i) (b i)⟩

theorem isFreeNilpotent_piMap_iff (N : ∀ i, Module.End R (F i)) (n : ℕ) :
    IsFreeNilpotent (LinearMap.piMap N) n ↔ ∀ i, IsFreeNilpotent (N i) n := by
  classical
  exact isFreeNilpotent_iff_forall_of_retracts
    (fun i => ⟨LinearMap.single R F i, proj i, LinearMap.ext fun v => funext fun j => by
      rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *], rfl, by ext v; simp⟩)
    (fun _ hx => funext hx)
    fun k _ hs => (Layer.piEquiv N 0 k).toEquiv.subsingleton_congr.mpr
      ⟨fun a b => funext fun i => (hs i).elim (a i) (b i)⟩

end IndexedFree

theorem isFreeNilpotent_prodMap_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (N₁ : Module.End R M₁) (N₂ : Module.End R M₂) (n : ℕ) :
    IsFreeNilpotent (N₁.prodMap N₂) n ↔ IsFreeNilpotent N₁ n ∧ IsFreeNilpotent N₂ n := by
  refine ⟨fun h => ⟨h.of_retract ⟨inl R M₁ M₂, fst R M₁ M₂, by ext <;> simp, rfl, by ext; rfl⟩,
    h.of_retract ⟨inr R M₁ M₂, snd R M₁ M₂, by ext <;> simp, rfl, by ext; rfl⟩⟩,
    fun ⟨h1, h2⟩ => (isFreeNilpotent_iff_subsingleton_bottomLayer _ n).mpr ⟨LinearMap.ext fun p =>
      Prod.ext
        (by simpa [h1.pow_eq_zero] using (LinearMap.congr_fun
          (comp_pow_eq_pow_comp (rfl : fst R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₁ ∘ₗ fst R M₁ M₂) n) p))
        (by simpa [h2.pow_eq_zero] using (LinearMap.congr_fun
          (comp_pow_eq_pow_comp (rfl : snd R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₂ ∘ₗ snd R M₁ M₂) n) p)),
      fun k hk => by
        have := (Layer.equivBottomLayer N₁ k).toEquiv.subsingleton_congr.mpr
          (((isFreeNilpotent_iff_subsingleton_bottomLayer _ _).mp h1).2 k hk)
        have := (Layer.equivBottomLayer N₂ k).toEquiv.subsingleton_congr.mpr
          (((isFreeNilpotent_iff_subsingleton_bottomLayer _ _).mp h2).2 k hk)
        exact ((Layer.equivBottomLayer _ k).symm.trans (Layer.prodEquiv N₁ N₂ 0 k)).toEquiv
          |>.subsingleton_congr.mpr inferInstance⟩⟩

section SubmoduleSplits

variable (N : Module.End R M) (n : ℕ)

theorem isFreeNilpotent_iff_of_isCompl {S T : Submodule R M}
    (hST : IsCompl S T) (hS : ∀ x ∈ S, N x ∈ S) (hT : ∀ x ∈ T, N x ∈ T) :
    IsFreeNilpotent N n ↔
      IsFreeNilpotent (N.restrict hS) n ∧ IsFreeNilpotent (N.restrict hT) n := by
  rw [← isFreeNilpotent_prodMap_iff,
    isFreeNilpotent_iff_of_equiv (N := (N.restrict hS).prodMap (N.restrict hT)) (N' := N)
      (Submodule.prodEquivOfIsCompl S T hST) (by ext ⟨x, y⟩ <;> simp)]

theorem isFreeNilpotent_iff_of_isInternal {ι : Type*} [DecidableEq ι]
    {S : ι → Submodule R M} (hS : DirectSum.IsInternal S) (hN : ∀ i, ∀ x ∈ S i, N x ∈ S i) :
    IsFreeNilpotent N n ↔ ∀ i, IsFreeNilpotent (N.restrict (hN i)) n := by
  rw [← isFreeNilpotent_directSum_iff,
    isFreeNilpotent_iff_of_equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS)
      (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => by
        simp only [comp_apply, DirectSum.lmap_lof]
        exact (DirectSum.coeLinearMap_of S i _).trans
          (congrArg N (DirectSum.coeLinearMap_of S i x).symm))]

end SubmoduleSplits

end FreeNilpotent

section ShortExactSection

variable {R A E B : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]

/-- A short exact sequence `0 → (A, N_A) —i→ (E, N_E) —q→ (B, N_B) → 0` of intertwining
endomorphisms over `[Ring R]`. -/
structure ShortExact (N_A : Module.End R A) (N_E : Module.End R E) (N_B : Module.End R B) where
  i : A →ₗ[R] E
  q : E →ₗ[R] B
  injective_i : Function.Injective i
  surjective_q : Function.Surjective q
  exact : Function.Exact i q
  intertwine_i : i ∘ₗ N_A = N_E ∘ₗ i
  intertwine_q : q ∘ₗ N_E = N_B ∘ₗ q

namespace ShortExact

/-- Short exact sequence associated to an `N`-invariant submodule `S ≤ M`. -/
def ofInvariantSubmodule {M : Type*} [AddCommGroup M] [Module R M]
    (N : Module.End R M) (S : Submodule R M) (hS : ∀ x ∈ S, N x ∈ S) :
    ShortExact (N.restrict hS) N (Submodule.mapQ S S N hS) :=
  ⟨S.subtype, S.mkQ, Subtype.val_injective, Submodule.mkQ_surjective S,
    LinearMap.exact_subtype_mkQ S, LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩

variable {N_A : Module.End R A} {N_E : Module.End R E} {N_B : Module.End R B}

/-- Short exact sequence associated to a surjective intertwining map `q : E →ₗ[R] B`. -/
def ofKer (q : E →ₗ[R] B) (hq : Function.Surjective q) (hqN : q ∘ₗ N_E = N_B ∘ₗ q) :
    ShortExact (N_E.restrict fun x hx => mem_ker.mpr ((LinearMap.congr_fun hqN x).trans
      (by rw [LinearMap.comp_apply, mem_ker.mp hx, map_zero]))) N_E N_B :=
  ⟨(ker q).subtype, q, Subtype.val_injective, hq,
    LinearMap.exact_iff.mpr (Submodule.range_subtype (ker q)).symm, LinearMap.ext fun _ => rfl, hqN⟩

theorem range_i_eq_ker_q (S : ShortExact N_A N_E N_B) : range S.i = ker S.q :=
  (LinearMap.exact_iff.mp S.exact).symm

@[simp]
theorem q_apply_i (S : ShortExact N_A N_E N_B) (a : A) : S.q (S.i a) = 0 :=
  mem_ker.mp (S.range_i_eq_ker_q ▸ ⟨a, rfl⟩)

theorem pow_eq_zero_left (S : ShortExact N_A N_E N_B) {n : ℕ} (hE : N_E ^ n = 0) : N_A ^ n = 0 :=
  LinearMap.ext fun a => S.injective_i (by
    simpa [hE] using LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_i n) a)

theorem pow_eq_zero_right (S : ShortExact N_A N_E N_B) {n : ℕ} (hE : N_E ^ n = 0) : N_B ^ n = 0 :=
  LinearMap.ext fun b => by
    obtain ⟨e, rfl⟩ := S.surjective_q b
    simpa [hE] using (LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_q n) e).symm

section HellerLocal

variable (S : ShortExact N_A N_E N_B) {m k : ℕ}
  (hpow : N_E ^ (k + m + 2) = 0) (hker : ker (N_E ^ (k + 1)) ≤ range (N_E ^ (m + 1)))
include hpow hker

/-- Subtraction-free local Heller-shift equivalence `BottomLayer N_B m ≃ₗ[R] TopLayer N_A k`
over `[Ring R]` under `N_E ^ (k + m + 2) = 0` and `ker (N_E ^ (k + 1)) ≤ range (N_E ^ (m + 1))`. -/
noncomputable def hellerTopEquivOfKerLeRange : BottomLayer N_B m ≃ₗ[R] TopLayer N_A k := by
  let P : Submodule R E := (range S.i).comap N_E ⊓ range (N_E ^ m)
  let Q : Submodule R E := range S.i ⊔ range (N_E ^ (m + 1))
  let ei := LinearEquiv.ofInjective S.i S.injective_i
  have hqp : ∀ r x, S.q ((N_E ^ r) x) = (N_B ^ r) (S.q x) :=
    fun r x => LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_q r) x
  have hip : ∀ r a, S.i ((N_A ^ r) a) = (N_E ^ r) (S.i a) :=
    fun r a => LinearMap.congr_fun (comp_pow_eq_pow_comp S.intertwine_i r) a
  have hia : ∀ (x : E) (hx : N_E x ∈ range S.i), S.i (ei.symm ⟨N_E x, hx⟩) = N_E x :=
    fun x hx => congrArg Subtype.val (ei.apply_symm_apply ⟨N_E x, hx⟩)
  have hqx : ∀ x ∈ P, S.q x ∈ ker N_B := fun x hx => by
    have hqN : N_E x ∈ ker S.q := S.range_i_eq_ker_q ▸ hx.1
    exact mem_ker.mpr ((LinearMap.congr_fun S.intertwine_q x).symm.trans (mem_ker.mp hqN))
  let f₁ : ↥P →ₗ[R] BottomLayer N_B m := ((ker N_B ⊓ range (N_B ^ (m + 1))).submoduleOf _).mkQ.comp
    (S.q.restrict fun x hx => ⟨hqx x hx, mapsTo_range_pow S.intertwine_q m hx.2⟩)
  have hsurj₁ : Function.Surjective f₁ := fun z =>
    Submodule.Quotient.induction_on _ z fun ⟨b, hbk, y, hy⟩ => by
      obtain ⟨e, rfl⟩ := S.surjective_q y
      have hqe : S.q ((N_E ^ m) e) = b := (hqp m e).trans hy
      exact ⟨⟨(N_E ^ m) e, Submodule.mem_comap.mpr (by
        rw [S.range_i_eq_ker_q, mem_ker, ← LinearMap.comp_apply, S.intertwine_q,
          LinearMap.comp_apply, hqe, mem_ker.mp hbk]), ⟨e, rfl⟩⟩,
        congrArg Submodule.Quotient.mk (Subtype.ext hqe)⟩
  have hker₁ : ker f₁ = Q.submoduleOf P := by
    ext ⟨x, hx⟩
    rw [mem_ker, show f₁ ⟨x, hx⟩ = 0 ↔ S.q x ∈ ker N_B ⊓ range (N_B ^ (m + 1)) from
      Submodule.Quotient.mk_eq_zero _]
    refine ⟨fun ⟨_, b, hb⟩ => ?_, fun hxQ => ⟨hqx x hx, ?_⟩⟩
    · obtain ⟨e, rfl⟩ := S.surjective_q b
      have hd : x - (N_E ^ (m + 1)) e ∈ range S.i := by
        rw [S.range_i_eq_ker_q, mem_ker, map_sub, hqp (m + 1) e, hb, sub_self]
      have hr : (N_E ^ (m + 1)) e ∈ range (N_E ^ (m + 1)) := ⟨e, rfl⟩
      simpa [Q, Submodule.submoduleOf, sub_add_cancel] using Submodule.add_mem_sup hd hr
    · rcases Submodule.mem_sup.mp hxQ with ⟨_, ⟨a, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
      exact ⟨S.q e, by rw [map_add, S.q_apply_i, zero_add, hqp (m + 1) e]⟩
  let g₂ : ↥P →ₗ[R] ↥(ker (N_A ^ (k + 1))) := (ei.symm.toLinearMap.comp
    (N_E.restrict (p := P) (q := range S.i) fun _ hx => hx.1)).codRestrict _ fun x =>
      mem_ker.mpr (S.injective_i (by
        obtain ⟨y, hy⟩ := x.2.2
        rw [map_zero, hip (k + 1), LinearMap.comp_apply, LinearEquiv.coe_coe, restrict_apply,
          hia x.1 x.2.1, ← hy, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ,
          ← pow_add, show k + 1 + 1 + m = k + m + 2 by omega, hpow, zero_apply]))
  let f₂ : ↥P →ₗ[R] TopLayer N_A k :=
    ((ker (N_A ^ k) ⊔ (range N_A ⊓ ker (N_A ^ (k + 1)))).submoduleOf _).mkQ.comp g₂
  have hsurj₂ : Function.Surjective f₂ := fun z =>
    Submodule.Quotient.induction_on _ z fun ⟨a, ha⟩ => by
      obtain ⟨y, hy⟩ := hker (mapsTo_ker_pow S.intertwine_i (k + 1) ha)
      rw [pow_succ', Module.End.mul_apply] at hy
      exact ⟨⟨(N_E ^ m) y, ⟨⟨a, hy.symm⟩, ⟨y, rfl⟩⟩⟩, congrArg Submodule.Quotient.mk
        (Subtype.ext (S.injective_i ((hia _ ⟨a, hy.symm⟩).trans hy)))⟩
  have hker₂ : ker f₂ = Q.submoduleOf P := by
    ext ⟨x, hx⟩
    set a := ei.symm ⟨N_E x, hx.1⟩
    rw [mem_ker, show f₂ ⟨x, hx⟩ = 0 ↔ a ∈ ker (N_A ^ k) ⊔ (range N_A ⊓ ker (N_A ^ (k + 1))) from
      Submodule.Quotient.mk_eq_zero _]
    have hi1 : ∀ z, S.i (N_A z) = N_E (S.i z) := LinearMap.congr_fun S.intertwine_i
    refine ⟨fun hmem => ?_, fun hxQ => ?_⟩
    · rcases Submodule.mem_sup.mp hmem with ⟨u, hu, _, ⟨⟨a₀, rfl⟩, _⟩, hau⟩
      have hd : x - S.i a₀ ∈ ker (N_E ^ (k + 1)) := by
        rw [mem_ker, pow_succ, Module.End.mul_apply, map_sub, ← hi1 a₀, ← hia x hx.1, ← map_sub,
          show a - N_A a₀ = u from sub_eq_of_eq_add hau.symm, ← hip k u, mem_ker.mp hu, map_zero]
      have hi : S.i a₀ ∈ range S.i := ⟨a₀, rfl⟩
      simpa [Q, Submodule.submoduleOf, add_sub_cancel] using Submodule.add_mem_sup hi (hker hd)
    · rcases Submodule.mem_sup.mp hxQ with ⟨_, ⟨a₀, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      have hd : a - N_A a₀ ∈ ker (N_A ^ k) := mem_ker.mpr (S.injective_i (by
        rw [map_zero, hip k, map_sub, hia _ hx.1, map_add, ← hi1 a₀, add_sub_cancel_left,
          ← Module.End.mul_apply, ← pow_succ, ← Module.End.mul_apply, ← pow_add,
          show k + 1 + (m + 1) = k + m + 2 by omega, hpow, zero_apply]))
      have hNA : N_A a₀ ∈ ker (N_A ^ (k + 1)) := sub_sub_cancel a (N_A a₀) ▸
        sub_mem (g₂ ⟨S.i a₀ + (N_E ^ (m + 1)) y, hx⟩).2 ((iterateKer N_A).mono k.le_succ hd)
      have hmemR : N_A a₀ ∈ range N_A ⊓ ker (N_A ^ (k + 1)) := ⟨⟨a₀, rfl⟩, hNA⟩
      simpa [sub_add_cancel] using Submodule.add_mem_sup hd hmemR
  exact (LinearMap.quotKerEquivOfSurjective f₁ hsurj₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ (hker₁.trans hker₂.symm)).trans
      (LinearMap.quotKerEquivOfSurjective f₂ hsurj₂))

/-- Subtraction-free local Heller-shift equivalence `BottomLayer N_B m ≃ₗ[R] BottomLayer N_A k`. -/
noncomputable def hellerEquivOfKerLeRange : BottomLayer N_B m ≃ₗ[R] BottomLayer N_A k :=
  (S.hellerTopEquivOfKerLeRange hpow hker).trans (BottomLayer.shiftEquiv N_A k)

section HellerEval

variable {x : E} {a : A} (hxm : x ∈ range (N_E ^ m)) (hia : S.i a = N_E x)
  (hxB : S.q x ∈ ker N_B ⊓ range (N_B ^ m))
include hxm hia

/-- Explicit evaluation of `hellerTopEquivOfKerLeRange` on `[S.q x]` when `S.i a = N_E x`. -/
theorem hellerTopEquivOfKerLeRange_mk (haA : a ∈ ker (N_A ^ (k + 1))) :
    S.hellerTopEquivOfKerLeRange hpow hker (Submodule.Quotient.mk ⟨S.q x, hxB⟩) =
      Submodule.Quotient.mk ⟨a, haA⟩ := by
  unfold hellerTopEquivOfKerLeRange
  dsimp only [LinearEquiv.trans_apply]
  have hxP : x ∈ (range S.i).comap N_E ⊓ range (N_E ^ m) := ⟨⟨a, hia⟩, hxm⟩
  refine (congrArg _ (congrArg _ ((LinearEquiv.symm_apply_eq _).mpr
    (LinearMap.quotKerEquivOfSurjective_apply_mk _ _
      (⟨x, hxP⟩ : ↥((range S.i).comap N_E ⊓ range (N_E ^ m)))).symm))).trans ?_
  rw [Submodule.quotEquivOfEq_mk]
  refine (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).trans ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (S.injective_i ((congrArg Subtype.val
    ((LinearEquiv.ofInjective S.i S.injective_i).apply_symm_apply ⟨N_E x, hxP.1⟩)).trans hia.symm)))

/-- Explicit evaluation of `hellerEquivOfKerLeRange` on `[S.q x]` when `S.i a = N_E x`. -/
theorem hellerEquivOfKerLeRange_mk (haA : (N_A ^ k) a ∈ ker N_A ⊓ range (N_A ^ k)) :
    S.hellerEquivOfKerLeRange hpow hker (Submodule.Quotient.mk ⟨S.q x, hxB⟩) =
      Submodule.Quotient.mk ⟨(N_A ^ k) a, haA⟩ := by
  rw [hellerEquivOfKerLeRange, LinearEquiv.trans_apply, S.hellerTopEquivOfKerLeRange_mk hpow hker
    hxm hia hxB (by simpa [mem_ker, pow_succ', Module.End.mul_apply] using haA.1),
    BottomLayer.shiftEquiv_mk]

end HellerEval

end HellerLocal

section HellerFree

variable (S : ShortExact N_A N_E N_B) {n : ℕ} (hF : IsFreeNilpotent N_E n)
include S hF

/-- Heller-shift `BottomLayer N_B (n - 2 - k) ≃ₗ[R] TopLayer N_A k` for `n`-free `N_E`. -/
noncomputable def hellerTopEquiv {k : ℕ} (hk : k < n - 1) :
    BottomLayer N_B (n - 2 - k) ≃ₗ[R] TopLayer N_A k :=
  S.hellerTopEquivOfKerLeRange
    (by rw [show k + (n - 2 - k) + 2 = n by omega]; exact hF.pow_eq_zero)
    (by rw [show n - 2 - k + 1 = n - (k + 1) by omega]; exact (hF (k + 1) (by omega)).le)

/-- Heller-shift `BottomLayer N_B (n - 2 - k) ≃ₗ[R] BottomLayer N_A k` for `n`-free `N_E`. -/
noncomputable def hellerEquiv {k : ℕ} (hk : k < n - 1) :
    BottomLayer N_B (n - 2 - k) ≃ₗ[R] BottomLayer N_A k :=
  (S.hellerTopEquiv hF hk).trans (BottomLayer.shiftEquiv N_A k)

/-- For any short exact sequence with `n`-free middle term `N_E`, `N_B` is `n`-free iff `N_A` is. -/
theorem isFreeNilpotent_iff : IsFreeNilpotent N_B n ↔ IsFreeNilpotent N_A n := by
  simp only [isFreeNilpotent_iff_subsingleton_bottomLayer,
    S.pow_eq_zero_left hF.pow_eq_zero, S.pow_eq_zero_right hF.pow_eq_zero, true_and]
  refine ⟨fun hB k hk => (S.hellerEquiv hF hk).toEquiv.subsingleton_congr.mp
      (hB (n - 2 - k) (by omega)), fun hA k hk => ?_⟩
  have e := S.hellerEquiv hF (k := n - 2 - k) (by omega)
  rw [show n - 2 - (n - 2 - k) = k by omega] at e
  exact e.toEquiv.subsingleton_congr.mpr (hA (n - 2 - k) (by omega))

end HellerFree

end ShortExact

end ShortExactSection

/-- An `m`-step `n`-free resolution `0 → (A, N_A) → F_{m-1} → ⋯ → F_0 → (B, N_B) → 0`. -/
inductive FreeResolution.{u₁, v₁} {R : Type u₁} [Ring R] (n : ℕ) :
    ℕ → ∀ {A B : Type v₁} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
    Module.End R A → Module.End R B → Type (max u₁ (v₁ + 1))
  | zero {A B : Type v₁} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      {N_A : Module.End R A} {N_B : Module.End R B} (e : A ≃ₗ[R] B)
      (he : e.toLinearMap ∘ₗ N_A = N_B ∘ₗ e.toLinearMap) : FreeResolution n 0 N_A N_B
  | succ {m : ℕ} {A K F B : Type v₁} [AddCommGroup A] [Module R A]
      [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B]
      {N_A : Module.End R A} {N_K : Module.End R K} {N_F : Module.End R F} {N_B : Module.End R B}
      (tail : FreeResolution n m N_A N_K) (step : ShortExact N_K N_F N_B)
      (hF : IsFreeNilpotent N_F n) : FreeResolution n (m + 1) N_A N_B

namespace FreeResolution

variable {R : Type u} [Ring R] {n m : ℕ} {A B : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {N_A : Module.End R A} {N_B : Module.End R B}

/-- Parity-indexed bottom-layer equivalence across an `m`-step `n`-free resolution. -/
noncomputable def bottomLayerEquiv (res : FreeResolution n m N_A N_B) {k : ℕ} (hk : k < n - 1) :
    BottomLayer N_B k ≃ₗ[R] BottomLayer N_A (if Even m then k else n - 2 - k) := by
  induction res generalizing k with
  | zero e he =>
    exact (BottomLayer.equiv e.symm (symm_comp_eq_comp_symm he) k).trans
      (Submodule.subquotientEquivOfEq (by simp) (by simp))
  | succ tail step hF ih =>
    rename_i m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have e₁ := step.hellerEquivOfKerLeRange (m := k) (k := n - 2 - k)
      (by rw [show n - 2 - k + k + 2 = n by omega]; exact hF.pow_eq_zero)
      (by rw [show k + 1 = n - (n - 2 - k + 1) by omega]; exact (hF (n - 2 - k + 1) (by omega)).le)
    have hidx : (if Even m' then n - 2 - k else n - 2 - (n - 2 - k)) =
        if Even (m' + 1) then k else n - 2 - k := by
      by_cases hm' : Even m' <;> simp [hm', Nat.even_add_one]
      omega
    exact (e₁.trans (ih (by omega))).trans
      (Submodule.subquotientEquivOfEq (by rw [hidx]) (by rw [hidx]))

noncomputable def bottomLayerEquivEven (res : FreeResolution n m N_A N_B) (hm : Even m) {k : ℕ}
    (hk : k < n - 1) : BottomLayer N_B k ≃ₗ[R] BottomLayer N_A k :=
  (res.bottomLayerEquiv hk).trans (Submodule.subquotientEquivOfEq (by simp [hm]) (by simp [hm]))

noncomputable def bottomLayerEquivOdd (res : FreeResolution n m N_A N_B) (hm : Odd m) {k : ℕ}
    (hk : k < n - 1) : BottomLayer N_B k ≃ₗ[R] BottomLayer N_A (n - 2 - k) :=
  (res.bottomLayerEquiv hk).trans (Submodule.subquotientEquivOfEq
    (by simp [Nat.not_even_iff_odd.mpr hm]) (by simp [Nat.not_even_iff_odd.mpr hm]))

/-- Every `m`-step `n`-free resolution preserves `IsFreeNilpotent` in both directions. -/
theorem isFreeNilpotent_iff (res : FreeResolution n m N_A N_B) :
    IsFreeNilpotent N_B n ↔ IsFreeNilpotent N_A n := by
  induction res with
  | zero e he => exact (isFreeNilpotent_iff_of_equiv e he).symm
  | succ _ step hF ih => exact (step.isFreeNilpotent_iff hF).trans ih

theorem isFreeNilpotent_of_subsingleton (res : FreeResolution n m N_A N_B) [Subsingleton A] :
    IsFreeNilpotent N_B n :=
  res.isFreeNilpotent_iff.mpr (IsFreeNilpotent.of_subsingleton N_A n)

end FreeResolution

end Module.End
