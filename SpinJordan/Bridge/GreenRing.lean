module

public import SpinJordan.Proof.Clifford
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.RepresentationRing.Induction
public import TauCeti.RepresentationTheory.Induction.Projection
public import TauCeti.RepresentationTheory.Tensor.Induction.Basic

set_option linter.style.header false

/-!
# Bridge: Jordan blocks as classes in TauCeti's Green ring

The freeness and divisibility proofs (extend Cor. 3.5, Thm 5.1, Thm 5.2, Cor. 5.3, Cor. 5.4 and
fce Prop. F1, organize-archive c2ff495) compute in the Green ring of a cyclic 2-group
`C = ⟨u⟩`. TauCeti (`v4.35.0+patch1`, 040e460) has that ring, `TauCeti.repRing K G`, the split
Grothendieck ring of `FDRep K G`, with induction `TauCeti.repRingInd`, the projection formula
`TauCeti.repRingInd_mul_repRingRes` and `TauCeti.indProjection`, and tensor induction
`Subgroup.tensorInducedRepresentation`.

This file places our operators in that framework.

* `cyclicRep n T hT` : an endomorphism `T` with `Tⁿ = 1` is a representation of the cyclic group
  `C_n = Multiplicative (ZMod n)`, with generator `ofAdd 1` acting by `T`
  (`cyclicRep_ofAdd_one`).
* `jordanBlock_pow_two_pow` : in characteristic 2, `J_d^(2^e) = 1` for `d ≤ 2^e`.
* `jordanRep`, `jordanFDRep`, `jordanClass` : the block `J_d` as a representation of `C_(2^e)`,
  as an object of `FDRep`, and as an element of `TauCeti.repRing`.
* `IsUnipotent.exists_cyclicRep` : every unipotent operator in characteristic 2, in particular a
  unipotent spin action, is a representation of some `C_(2^e)` with generator acting by it.

`docs/statements-design.md` lists which steps of the freeness and divisibility proofs TauCeti
covers and which are missing, for example `Ind J_m = J_(cm)`.
-/

@[expose] public section

namespace SpinJordan

open Module

section Cyclic

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `T` with `Tⁿ = 1`, `n ≠ 0`, as a unit of `End M`. -/
noncomputable abbrev cyclicUnit (n : ℕ) [NeZero n] (T : Module.End K M) (hT : T ^ n = 1) :
    (Module.End K M)ˣ :=
  Units.ofPowEqOne T n hT (NeZero.ne n)

/-- **`T` with `Tⁿ = 1` as a representation of the cyclic group `C_n`**, the generator `ofAdd 1`
of `Multiplicative (ZMod n)` acting by `T`. -/
noncomputable def cyclicRep (n : ℕ) [NeZero n] (T : Module.End K M) (hT : T ^ n = 1) :
    Representation K (Multiplicative (ZMod n)) M :=
  (Units.coeHom (Module.End K M)).comp
    (AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
      ⟨zmultiplesHom (Additive (Module.End K M)ˣ) (Additive.ofMul (cyclicUnit n T hT)), by
        rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, Units.pow_ofPowEqOne, ofMul_one]⟩))

/-- The generator of `C_n` acts by `T`. -/
theorem cyclicRep_ofAdd_one (n : ℕ) [NeZero n] (T : Module.End K M) (hT : T ^ n = 1) :
    cyclicRep n T hT (Multiplicative.ofAdd 1) = T := by
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := Int.cast_one.symm
  simp only [cyclicRep, MonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, h1, ZMod.lift_coe,
    zmultiplesHom_apply, one_zsmul, toMul_ofMul, Units.coeHom_apply]
  rfl

end Cyclic

section Jordan

variable (K : Type*) [Field K] [CharP K 2]

/-- In characteristic 2, `J_d^(2^e) = 1` when `d ≤ 2^e`. -/
theorem jordanBlock_pow_two_pow {d e : ℕ} (hd : d ≤ 2 ^ e) : jordanBlock K d ^ (2 ^ e) = 1 := by
  have h2 : (2 : Module.End K (Fin d → K)) = 0 := two_eq_zero_of_charP (K := K)
  have hN : shift K d ^ (2 ^ e) = 0 :=
    LinearMap.ext fun v ↦ funext fun i ↦ by
      rw [shift_pow_apply]
      have : ¬ i.1 + 2 ^ e < d := by omega
      simp [this]
  have := sub_one_pow_two_pow_of_two_eq_zero h2 (jordanBlock K d) e
  rwa [jordanBlock, add_sub_cancel_left, hN, eq_comm, sub_eq_zero] at this

/-- **The Jordan block `J_d` as a representation of `C_(2^e)`**, for `d ≤ 2^e`. -/
noncomputable def jordanRep (e d : ℕ) (hd : d ≤ 2 ^ e) :
    Representation K (Multiplicative (ZMod (2 ^ e))) (Fin d → K) :=
  cyclicRep (2 ^ e) (jordanBlock K d) (jordanBlock_pow_two_pow K hd)

/-- The generator of `C_(2^e)` acts on `jordanRep` by `J_d`. -/
theorem jordanRep_ofAdd_one (e d : ℕ) (hd : d ≤ 2 ^ e) :
    jordanRep K e d hd (Multiplicative.ofAdd 1) = jordanBlock K d :=
  cyclicRep_ofAdd_one _ _ _

/-- `J_d` as an object of `FDRep K C_(2^e)`. -/
noncomputable abbrev jordanFDRep (e d : ℕ) (hd : d ≤ 2 ^ e) :
    FDRep K (Multiplicative (ZMod (2 ^ e))) :=
  FDRep.of (jordanRep K e d hd)

/-- **The class `[J_d]` in TauCeti's Green ring** `TauCeti.repRing K C_(2^e)`. -/
noncomputable def jordanClass (e d : ℕ) (hd : d ≤ 2 ^ e) :
    TauCeti.repRing K (Multiplicative (ZMod (2 ^ e))) :=
  TauCeti.SplitK0.of (jordanFDRep K e d hd)

end Jordan

section Unipotent

variable {K M : Type*} [Field K] [CharP K 2] [AddCommGroup M] [Module K M]

/-- **A unipotent operator is a representation of a cyclic 2-group.** In characteristic 2 a
unipotent `T`, for example a unipotent spin action, satisfies `T^(2^e) = 1` for some `e`, and is
then the action of the generator of `C_(2^e)`. -/
theorem IsUnipotent.exists_cyclicRep {T : Module.End K M} (hT : IsUnipotent T) :
    ∃ (e : ℕ) (hTe : T ^ (2 ^ e) = 1),
      cyclicRep (2 ^ e) T hTe (Multiplicative.ofAdd 1) = T := by
  obtain ⟨e, he⟩ := hT.exists_pow_two_pow_eq_one
  exact ⟨e, he, cyclicRep_ofAdd_one _ _ _⟩

end Unipotent

end SpinJordan
