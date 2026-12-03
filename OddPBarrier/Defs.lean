module

public import SpinJordan.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import TauCeti.LinearAlgebra.SymmetricPower.Basic

set_option linter.style.header false

/-!
# Core definitions for odd-characteristic half-spin proof barriers (COD-338 / COD-343)

Every definition that the barrier statements in `OddPBarrier` use, reusing the characteristic-free
Jordan-type definitions (`rankSeq`, `blockCount`, `IsUnipotent`, `shift`, `jordanBlock`,
`jordanEquiv`) from `SpinJordan/Defs.lean` (`cod-335-statements` `73f226e`).

Mathematical sources in `conv_dump/organize-archive`:
* `papers/oddp-parity-note/oddp-parity-note.md` (`a392de0`)
* `results/half-spin-oddp-solve.md` and `results/half-spin-oddp-check.md` (`f21407e`)
* `results/half-spin-oddp-n1-contra.md` and
  `results/half-spin-oddp-n1-factcheck-contra.md` (`632c10a`)
* `results/half-spin-oddp-n1-contra-r2.md` and
  `results/half-spin-oddp-n1-factcheck-contra-r2.md` (`632c10a`)
* `results/half-spin-oddp-kgen-phi-extend.md` and
  `results/half-spin-oddp-kgen-phi-factcheck-extend.md` (`25a6757`)
* `results/half-spin-oddp-ar-referee.md` (`4e66299`)
* `results/half-spin-oddp-lefschetz-note.md` (`55b3c39`)
* `results/half-spin-oddp-gauss-reduction.md` (`57de803`)

Definitions:
* `sdim p f` : the mod-`p` superdimension `∑_c blockCount f c * (-1)^(c + 1) * c` in `ZMod p`.
* `n1 f` : the multiplicity `blockCount f 1` of the trivial Jordan block `J_1`.
* `InIp p f` : every Jordan block of `f` has size divisible by `p` (ideal `I_p`).
* `SameModIp p f g` : `f` and `g` have the same non-`p`-divisible Jordan block counts.
* `HasParity p f ε` : every non-`p`-divisible Jordan block of `f` has size parity `ε`.
* `extMap r f`, `symMap r f` : induced group-like actions on `⋀^r M` and `Sym^r M`.
* `ExtEven K M`, `ExtOdd K M`, `extEven f`, `extOdd f` : half-spin models `Λ^ev M`, `Λ^odd M`.
* `BottomLayer D c`, `bottomLayerMap D x hDx c` : the bottom-layer multiplicity space
  `F_c(M) = (ker D ∩ im D^(c - 1)) / (ker D ∩ im D^c)` with its induced action.
* `derivationExt r N` : the Lie-algebra derivation action on `⋀^r M` induced by a nilpotent `N`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan
open scoped TensorProduct

section Superdim

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The mod-`p` superdimension of a unipotent endomorphism `f`,
`sdim(f) = ∑_{c=1}^{dim M} blockCount f c * (-1)^(c + 1) * c` in `ZMod p`
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`). -/
noncomputable def sdim (p : ℕ) [FiniteDimensional K M] (f : Module.End K M) : ZMod p :=
  ∑ c ∈ Finset.Icc 1 (finrank K M),
    (blockCount f c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p))

/-- The multiplicity `n_1(f)` of the trivial block `J_1`
(`results/half-spin-oddp-n1-dossier.md` §2, `632c10a`). -/
noncomputable def n1 (f : Module.End K M) : ℕ :=
  blockCount f 1

/-- `f` lies in the negligible / induced ideal `I_p`: every Jordan block has size divisible by `p`
(`results/half-spin-oddp-solve.md` §5, `f21407e`). -/
def InIp (p : ℕ) (f : Module.End K M) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c = 0

/-- `f` and `g` have the same image modulo `I_p`: identical multiplicities for all Jordan blocks
of size prime to `p` (`results/half-spin-oddp-solve.md` §6, `f21407e`). -/
def SameModIp (p : ℕ) (f : Module.End K M) (g : Module.End K N) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c = blockCount g c

/-- Every Jordan block of `f` of size prime to `p` has parity `ε` in `ZMod 2`
(`papers/oddp-parity-note/oddp-parity-note.md` §2, `a392de0`). -/
def HasParity (p : ℕ) (f : Module.End K M) (ε : ZMod 2) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c ≠ 0 → (c : ZMod 2) = ε

end Superdim

section ExteriorSymmetric

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The group-like action `Λ^r(f)` on the `r`-th exterior power `⋀[K]^r M`. -/
noncomputable def extMap (r : ℕ) (f : Module.End K M) : Module.End K (⋀[K]^r M) :=
  exteriorPower.map r f

/-- The group-like action `S^r(f)` on the `r`-th symmetric power `Sym[K]^r M`. -/
noncomputable def symMap {K : Type} {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (r : ℕ) (f : Module.End K M) : Module.End K (Sym[K]^r M) :=
  SymmetricPower.map f

variable (K M)

/-- The even exterior power `Λ^ev(M) = ⨁_{r even, r ≤ dim M} ⋀^r M`, modeling the half-spin
module `S⁺` for a very even unipotent element (`results/half-spin-oddp-solve.md` Prop. 2.2,
`f21407e`). -/
abbrev ExtEven [FiniteDimensional K M] : Type _ :=
  ∀ r : {r : Fin (finrank K M + 1) // Even r.1}, ⋀[K]^r.1.1 M

/-- The odd exterior power `Λ^odd(M) = ⨁_{r odd, r ≤ dim M} ⋀^r M`, modeling the half-spin
module `S⁻` for a very even unipotent element (`results/half-spin-oddp-solve.md` Prop. 2.2,
`f21407e`). -/
abbrev ExtOdd [FiniteDimensional K M] : Type _ :=
  ∀ r : {r : Fin (finrank K M + 1) // Odd r.1}, ⋀[K]^r.1.1 M

variable {K M}

/-- The action `Λ^ev(f)` on `ExtEven K M`. -/
noncomputable def extEven [FiniteDimensional K M] (f : Module.End K M) :
    Module.End K (ExtEven K M) :=
  LinearMap.piMap fun r ↦ extMap r.1.1 f

/-- The action `Λ^odd(f)` on `ExtOdd K M`. -/
noncomputable def extOdd [FiniteDimensional K M] (f : Module.End K M) :
    Module.End K (ExtOdd K M) :=
  LinearMap.piMap fun r ↦ extMap r.1.1 f

end ExteriorSymmetric

section BottomLayers

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The numerator `K_c = ker D ∩ im D^(c - 1)` of the `c`-th bottom layer
(`results/half-spin-oddp-n1-contra-r2.md` §2, `632c10a`). -/
def layerNum (D : Module.End K M) (c : ℕ) : Submodule K M :=
  LinearMap.ker D ⊓ LinearMap.range (D ^ (c - 1))

/-- The denominator `ker D ∩ im D^c` viewed inside `layerNum D c`. -/
def layerDen (D : Module.End K M) (c : ℕ) : Submodule K (layerNum D c) :=
  (LinearMap.ker D ⊓ LinearMap.range (D ^ c)).comap (layerNum D c).subtype

/-- The `c`-th bottom layer `F_c(M) = (ker D ∩ im D^(c - 1)) / (ker D ∩ im D^c)`
(`results/half-spin-oddp-n1-contra-r2.md` §2, `632c10a`). -/
abbrev BottomLayer (D : Module.End K M) (c : ℕ) : Type _ :=
  layerNum D c ⧸ layerDen D c

/-- An endomorphism `x` commuting with `D` preserves `ker D ∩ im D^k` for every `k`. -/
theorem mapsTo_ker_inf_range_pow {D x : Module.End K M} (hDx : Commute D x) (k : ℕ) :
    Submodule.map x (LinearMap.ker D ⊓ LinearMap.range (D ^ k)) ≤
      LinearMap.ker D ⊓ LinearMap.range (D ^ k) := by
  rintro _ ⟨v, ⟨hvker, ⟨w, rfl⟩⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · change x ((D ^ k) w) ∈ LinearMap.ker D
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, hDx.eq, Module.End.mul_apply,
      LinearMap.mem_ker.mp hvker, map_zero]
  · refine ⟨x w, ?_⟩
    have hpow : Commute (D ^ k) x := hDx.pow_left k
    simpa only [Module.End.mul_apply] using LinearMap.congr_fun hpow.eq w

/-- The induced action of an endomorphism `x` commuting with `D` on the `c`-th bottom layer
`F_c(M)` (`results/half-spin-oddp-n1-contra-r2.md` Prop. 2.1, `632c10a`). -/
def bottomLayerMap (D x : Module.End K M) (hDx : Commute D x) (c : ℕ) :
    Module.End K (BottomLayer D c) :=
  Submodule.mapQ (layerDen D c) (layerDen D c)
    (LinearMap.restrict x fun v hv ↦ mapsTo_ker_inf_range_pow hDx (c - 1) ⟨v, hv, rfl⟩)
    (by
      intro v hv
      exact mapsTo_ker_inf_range_pow hDx c ⟨v.1, hv, rfl⟩)

end BottomLayers

section Derivation

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The Lie-algebra derivation alternating map
`v ↦ ∑_i ιMulti (update v i (N (v i)))` on `⋀^r M` (`results/half-spin-oddp-lefschetz-note.md`
§1, `55b3c39`). -/
noncomputable def derivationExtAlt (r : ℕ) (N : Module.End K M) :
    M [⋀^Fin r]→ₗ[K] (⋀[K]^r M) :=
  AlternatingMap.mk
    (MultilinearMap.mk'
      (fun v ↦ ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))))
      (fun v j x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Function.update_idem, map_add,
            (exteriorPower.ιMulti K r).map_update_add]
        · have hne : Function.update v j (x + y) i = v i := Function.update_of_ne hij _ _
          have hne1 : Function.update v j x i = v i := Function.update_of_ne hij _ _
          have hne2 : Function.update v j y i = v i := Function.update_of_ne hij _ _
          rw [hne, hne1, hne2, ← Function.update_comm hij (N (v i)) (x + y) v,
            ← Function.update_comm hij (N (v i)) x v, ← Function.update_comm hij (N (v i)) y v]
          exact (exteriorPower.ιMulti K r).map_update_add _ j x y)
      (fun v j c x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Function.update_idem, map_smul,
            (exteriorPower.ιMulti K r).map_update_smul]
        · have hne : Function.update v j (c • x) i = v i := Function.update_of_ne hij _ _
          have hne1 : Function.update v j x i = v i := Function.update_of_ne hij _ _
          rw [hne, hne1, ← Function.update_comm hij (N (v i)) (c • x) v,
            ← Function.update_comm hij (N (v i)) x v]
          exact (exteriorPower.ιMulti K r).map_update_smul _ j c x))
    (fun v j k hv hjk ↦ by
      change ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))) = 0
      have hsub : ({j, k} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hjk]
        have hswap : Function.update v k (N (v k)) =
            (Function.update v j (N (v j))) ∘ Equiv.swap j k := by
          funext l
          simp only [Function.comp_apply]
          by_cases hlj : l = j
          · subst hlj
            rw [Function.update_of_ne hjk, Equiv.swap_apply_left,
              Function.update_of_ne hjk.symm, hv]
          · by_cases hlk : l = k
            · subst hlk
              rw [Function.update_self, Equiv.swap_apply_right, Function.update_self, hv]
            · rw [Function.update_of_ne hlk, Equiv.swap_apply_of_ne_of_ne hlj hlk,
                Function.update_of_ne hlj]
        rw [hswap, (exteriorPower.ιMulti K r).map_swap _ hjk, add_neg_cancel]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact (exteriorPower.ιMulti K r).map_eq_zero_of_eq _ (i := j) (j := k)
          (by rw [Function.update_of_ne (Ne.symm hi.1), Function.update_of_ne (Ne.symm hi.2), hv])
          hjk)

/-- The Lie-algebra derivation action `D` on `⋀[K]^r M` induced by `N : End_K(M)`
(`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`;
`results/half-spin-oddp-lefschetz-note.md` §1, `55b3c39`). -/
noncomputable def derivationExt (r : ℕ) (N : Module.End K M) : Module.End K (⋀[K]^r M) :=
  exteriorPower.alternatingMapLinearEquiv (derivationExtAlt r N)

@[simp]
theorem derivationExt_ιMulti (r : ℕ) (N : Module.End K M) (v : Fin r → M) :
    derivationExt r N (exteriorPower.ιMulti K r v) =
      ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))) := by
  simp [derivationExt, derivationExtAlt]

end Derivation

end OddPBarrier
