import SpinJordan.Bridge.GreenRing
import SpinJordan.Bridge.KrullSchmidt
import SpinJordan.Bridge.SpinAction
import SpinJordan.Defs
import SpinJordan.Proof.Clifford
import SpinJordan.Proof.Hesselink
import SpinJordan.Proof.InvariantForm
import SpinJordan.Proof.SpinAction
import SpinJordan.Proof.Tensor
import SpinJordan.Sanity
import SpinJordan.Statements

/-!
# SpinJordan

Jordan types of unipotent elements on spin modules in characteristic 2.

The definitions a reader must check are in `SpinJordan/Defs.lean`, and the main
results are stated in `SpinJordan/Statements.lean`. Every other file is
machine-checked proof. `SpinJordan/Proof/` holds the proofs of the main statements and
`SpinJordan/Bridge/` connects our definitions with TauCeti's.
-/
