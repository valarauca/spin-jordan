module

public import SpinJordan.Defs
public import SpinJordan.Statements
import SpinJordan.Bridge.SpinAction
import SpinJordan.Proof.Clifford
import SpinJordan.Proof.Hesselink
import SpinJordan.Proof.InvariantForm
import SpinJordan.Proof.SpinAction
import SpinJordan.Proof.Tensor

set_option linter.style.header false

/-!
# SpinJordan

Jordan types of unipotent elements on spin modules in characteristic 2, built on `JordanCore`.

The definitions a reader must check are in `SpinJordan/Defs.lean` (re-exporting the shared
Jordan-type core from `JordanCore/Defs.lean`), and the main results are stated in
`SpinJordan/Statements.lean`. `SpinJordan/Proof/` holds the proofs of the main statements and
`SpinJordan/Bridge/SpinAction.lean` connects our definitions with TauCeti's hyperbolic Fock model.
-/
