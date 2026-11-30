# spin-jordan

Lean 4 formalization of Jordan types of unipotent elements on spin modules in characteristic 2.

## Layout

- `SpinJordan/Defs.lean` holds every definition the main statements use. A reader checks it by eye.
- `SpinJordan/Statements.lean` states the main results. A reader checks it by eye.
- Every other file is machine-checked proof. An axiom check on the main statements shows only `propext`, `Classical.choice` and `Quot.sound`.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0`. The Clifford action on the basic spin module comes from [ham-spin](https://github.com/valarauca/ham-spin) at `c7b3809`.

```
lake exe cache get
lake build
```
