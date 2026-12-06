# spin-jordan

Lean 4 formalization of Jordan types of unipotent elements on spin, half-spin, exterior, and truncated symmetric representations across characteristic $0$, characteristic $2$, characteristic $3$, and odd characteristic $p$.

## Architecture

Single Lake package (`lakefile.toml`) structured in strict Lean 4.35.0 `module` layers (private `import` by default; `public import` only for signature types; opaque `public section`):

- **`JordanCore`** (Layer 0): Bundled unipotent/nilpotent modules, Krull–Schmidt conjugacy, `TauCeti.Matrix.Echelon` exact matrix rank, unified `J_a ⊗ J_b` & Clebsch–Gordan, restriction `f^p`, exterior algebra & Hodge/contraction, cyclic/permutation orbit freeness, `BottomLayer` functor, and unified `PolyDeg`/`TruncPoly`/`TruncAlg`/Koszul exactness.
- **`SpinJordan`** (Layer 2a): Characteristic-2 spin-module Jordan types. [SpinJordan/Defs.lean](SpinJordan/Defs.lean) holds definitions; [SpinJordan/Statements.lean](SpinJordan/Statements.lean) is a machine-checked private-import statement facade.
- **`OddPJordan`** (Layer 1 + Layer 2b):
  - `Engine/`: `VerP`, `VerPMonoidal` ($Ver_3 \simeq sVec_K$), unified `GradedExpAlg`, `ExtSplitting`, `TruncSym`.
  - `Char0/`: Characteristic-0 regular unipotent half-spin theorems.
  - `Char3/`: Characteristic-3 complete theorem (isolated dependency cone).
  - `Ten/`: `TenJ2`, `TenHeller`, `TheoremT`, `LucasClosure`.
  - `GeneralP/`: `SymPKoszul`, `Theorem3And67`, `CommutingCC`, `BCoreFamilies`, `TowerLifting`.
  - `SpinBridge/`: `CayleyNormalForm`, `SpinGroupModel` (via `TauCeti` transvections), `Headlines`.
  - `Research/`: `HookCheck`, `NormalForm`, `CartierAndPairing`, `GreenRingAndQ12`, `QuietSpecies`, `J1Quotient`, `ConnectingMap`.
  - [OddPJordan/Statements.lean](OddPJordan/Statements.lean): Machine-checked private-import statement facade.
- **`OddPBarriers`** (Layer 2c, first-class in `defaultTargets`): Distinct proof obstructions and counterexamples (`B1`, `B4`, `B5`, `B10`–`B13`, `B-K`, `B-A`, `B-O1`, `SPLIT`, `StableK0`, `GaussCircularity`, `DoubleSemisimpBarrier`, `VerlindeObstruction`, `TwoLayerSymmetry`), summarized in [OddPBarriers/Statements.lean](OddPBarriers/Statements.lean).
- **`Checks`** (opt-in target): Automated axiom audit ([Checks/AxiomAudit.lean](Checks/AxiomAudit.lean)) and witness non-vacuity checks ([Checks/Sanity.lean](Checks/Sanity.lean)).

## Build

Lean `v4.35.0`, Mathlib `v4.35.0`, and [TauCeti](https://github.com/TauCetiProject/TauCeti) (`040e460`).

```bash
lake exe cache get
lake build               # builds JordanCore, SpinJordan, OddPJordan, OddPBarriers
lake build Checks        # builds opt-in Sanity + AxiomAudit
lake env lean Checks/AxiomAudit.lean
```
