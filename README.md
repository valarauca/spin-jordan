# spin-jordan

Lean 4 formalization of Jordan types of unipotent elements on spin modules in characteristic 2.

## Layout

- `SpinJordan/Defs.lean` holds every definition the main statements use. A reader checks it by eye.
- `SpinJordan/Statements.lean` states the main results. A reader checks it by eye.
- Every other file is machine-checked proof. `SpinJordan/Proof/` proves main statements and `SpinJordan/Bridge/` connects the definitions with TauCeti's. An axiom check on the proved statements shows only `propext`, `Classical.choice` and `Quot.sound`.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0`. [TauCeti](https://github.com/TauCetiProject/TauCeti) at `v4.35.0+patch1` (`040e460`) supplies proof tools: the symplectic basis theorem, the exterior model of the spin module, Krull-Schmidt and the Green ring. The lakefile also requires [ham-spin](https://github.com/valarauca/ham-spin) at `c7b3809`, which nothing imports yet.

```
lake exe cache get
lake build
```
