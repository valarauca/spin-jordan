module

public import OddPBarrier.Defs
public import OddPBarrier.Basic
public import OddPBarrier.ExteriorProd
public import OddPBarrier.Semisimplification
public import OddPBarrier.Koszul
public import OddPBarrier.Restriction
public import OddPBarrier.StableK0
public import OddPBarrier.GaussCircularity
public import OddPBarrier.SplitCounterexample
public import OddPBarrier.ParityEquivalence
public import OddPBarrier.LieFilter
public import OddPBarrier.AdditionalBarriers
public import OddPBarrier.Statements
public import OddPBarrier.Sanity

set_option linter.style.header false

/-!
# OddPBarrier

Lean 4 formalization of the accepted and reviewed proof barriers for `COD-338` / `COD-340..343`
(half-spin Jordan types of very even unipotent classes in odd characteristic).
See `OddPBarrier/Statements.lean` for the full catalog of barriers and source citations.
-/
