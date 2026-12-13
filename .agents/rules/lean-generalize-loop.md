# Mandatory Lean Generalization Workflow (`spin-jordan`)

Every planned or requested edit to any `.lean` file in `spin-jordan` MUST go through the `lean-generalize-loop` workflow (`run_workflow` with `/home/valarauca/.gemini/config/skills/lean-generalize-loop/scripts/lean_generalize_loop.py`).

## Mechanical PreToolUse Enforcement (`spin-jordan/.agents/hooks.json`)

This rule is mechanically enforced by stateless PreToolUse scripts (`lean-workflow-gate`, `lean-structure`, `lean-dedup`):
- **Primary / direct agents are IMMEDIATELY HALTED (`decision: "deny"`)** if they attempt `write_file`, `edit_file`, or mutating `run_command` calls targeting any `.lean` file in `spin-jordan` outside `lean-generalize-loop` Agent C, or attempt to forge Agent C via `invoke_subagent`.
- **Silent hook modification is gated (`force_ask`).**
- **Structural budget (ratcheting — matching `structure-lean.py`, enforced live even inside Agent C):**
  - **File length & effective formatted length:** `<= 500` lines (`LEAN_MAX_FILE_LINES=500`, `effective_lines` counts stripped inter-declaration blank lines + excess `;`-chained tactics beyond `LEAN_SEMI_ALLOWANCE=12`, blocking cap-cramming)
  - **Declaration length:** `<= 150` lines (`LEAN_MAX_DECL_LINES=150`)
  - **Branch / cyclomatic complexity:** `<= 18` (`LEAN_MAX_COMPLEXITY=18`)
  - **One-way library imports:** `ForMathlib` -> `Core` -> `Theory` -> `Main`
- **Anti-workaround guards:**
  - Repo-wide alpha-renamed + constant-normalized proof-skeleton clones, parameter-shifted shape clones (`map R f` vs `map R n f`), and cross-file same-name mirror clones across ALL project `.lean` files (not just siblings).
  - Micro-wrapper / `private abbrev` spam guard (`> 2` newly added single/dual-use private abbrevs or `<= 6`-line private helpers blocked).
  - Zero newly introduced `sorry`, `admit`, `axiom`, `unsafe`, or `implemented_by`.

## Core Mathematical Standard (Not Superficial Deduplication)

The purpose of the A -> B <-> C loop is to **force genuine mathematical generalization** (see also `spin-jordan/CLAUDE.md`):
- Collapse special-value lemmas (`p = 1`, `p = 2`, `p >= 3`, `k = 1`/`2`, `c = 2`, `d <= 36`) into ONE general parameterized theorem with its exact characterizing hypothesis.
- Relax overly narrow typeclasses and concrete coordinate types (`Field` -> `CommRing`, `Fin d -> K` -> abstract `[Module K V]`, fixed algebra -> `LinearExpAlg` / character `ε` / predicate `P`).
- Lift genuinely reusable lemmas to `ForMathlib/` and canonical bundled objects/APIs to `Core/`, migrate all callers, and **delete** subsumed specialized copies (no `_v2`/`_new`/`_aux2` siblings, no compatibility shims, no isolated proof towers, and no sinking single-theorem proof steps into lower layers merely to shrink upper layers).
- **Non-vacuity & non-degeneracy audit:** Reviewer B enforces a 4-point non-vacuity check (hypothesis satisfiability/non-collapse at interior and boundary values, conclusion non-tautology across claimed regimes, proof-body inspection for dead-hypothesis boundary discharges, and docstring-vs-type fidelity) backed by a hard `vacuity_detected` approval gate.
- Never try to game `lean-dedup`, `lean-structure`, or `lean-workflow-gate` with variable renaming, tactic reordering, line-joining, `step1`/`step2`/`step3` one-use chop-ups, cap-driven linear file splitting, or `private abbrev`/micro-wrapper spam.
- Report before/after layer-shift line counts (`ForMathlib+Core` vs `Theory+Main`, computed automatically in `lean_generalize_loop.py`'s output).

## Procedure

1. Read `/home/valarauca/.gemini/config/skills/lean-generalize-loop/SKILL.md`.
2. Launch `run_workflow` with `ScriptPath="/home/valarauca/.gemini/config/skills/lean-generalize-loop/scripts/lean_generalize_loop.py"`, `Cwd="/home/valarauca/Documents/math/prefect-pairing/spin-jordan"`, and `Args` specifying `repo_dir`, `task` (or `proposal`), and `target_files` (defaults: `max_rounds = 5`, `max_consec_lean_fails = 25` consecutive failures between passes with no total failure cap, `max_file_lines = 500`, `max_decl_lines = 150`, `max_cc = 18`).

## Inside Agent C (No Recursive Loops)

When you ARE executing as **Agent C** inside an active `lean-generalize-loop` workflow (carrying `<LEAN_GENERALIZE_LOOP_ROLE>IMPLEMENTER_C</LEAN_GENERALIZE_LOOP_ROLE>` and Reviewer B's contract), edit `.lean` files and run Lean/Lake directly per Reviewer B's contract — NEVER invoke `lean-generalize-loop` recursively.
