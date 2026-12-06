import Lean
import SpinJordan
import OddPJordan
import OddPBarriers

open Lean

/-!
# Automated Axiom Audit (`Checks.AxiomAudit`)

Verifies that every public theorem across `SpinJordan`, `OddPJordan`, and
`OddPBarriers` depends exclusively on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with an explicit allowlist ONLY
for the two pre-existing characteristic-2 `sorry`s in `SpinJordan/Statements.lean`.
-/

namespace Checks.AxiomAudit

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def preExistingSorryAllowlist : Array Name :=
  #[`SpinJordan.solve_thm31_char2_even_blocks,
    `SpinJordan.solve_thm31_char2_half_spin_sep]

private def isTargetNamespace (n : Name) : Bool :=
  match n.getRoot with
  | `SpinJordan | `OddPJordan | `OddPBarriers | `JordanCore => true
  | _ => false

private def isPrivateOrInternal (n : Name) : Bool :=
  isPrivateName n || n.isInternalDetail

#eval show MetaM Unit from do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut failures : Array (Name × Array Name) := #[]
  for (name, cinfo) in env.constants.map₁.toList do
    if isTargetNamespace name && !isPrivateOrInternal name then
      match cinfo with
      | .thmInfo _ =>
        checked := checked + 1
        let axioms ← Lean.collectAxioms name
        let bad := axioms.filter fun ax =>
          !allowedAxioms.contains ax &&
          !(ax == `sorryAx && preExistingSorryAllowlist.contains name)
        if !bad.isEmpty then
          failures := failures.push (name, bad)
      | _ => pure ()
  if !failures.isEmpty then
    let lines := failures.toList.map fun (n, axs) => s!"  - {n}: {axs.toList}"
    throwError m!"Axiom audit failed on {failures.size} theorem(s):\n{"\n".intercalate lines}"
  IO.println s!"AxiomAudit PASSED: verified {checked} public theorems across JordanCore/SpinJordan/OddPJordan/OddPBarriers (standard axioms only)."

end Checks.AxiomAudit
