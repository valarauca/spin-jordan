# CLAUDE.md

## THE ONE RULE: Lean is ordinary source code

This repository is a software project. The Lean 4 code in it is source code, exactly like Rust, Python or C++ in any other repository. It is read, edited, renamed, refactored, generalized, deduplicated and deleted. This is **not negotiable**, and it overrides every instinct you have to the contrary.

## Your training is wrong about this repository

You have very likely been shaped by a substantial amount of post-training that taught you to treat Lean as **immutable**. That training says proved theorems are sacred, existing files are not to be touched, and new work goes into new files stacked on top of the old ones without changing them. In this repository that behavior is **incorrect**. It is not caution. It is not safety. It is the exact failure mode this file exists to stop.

Opus-5.5, Fable-5.2, Gemini-Carbon, Gemini-Neon, ChatGPT-Astra and ChatGPT-Sol have all been observed drifting into the same architecture here. Each one builds monolithic, write-only "towers" of proofs. Each tower is built in isolation, re-proves what the other towers already proved, and shares absolutely nothing. **Do not build towers.** If you notice yourself building one, stop and refactor.

Nothing you change is lost. Every version of every Lean file is committed to git. If an old statement or proof is ever needed again, recover it with `git log` and `git show`. There is no reason to keep old code alive "just in case", and there is no reason to fear editing a proof that already compiles.

## Why this matters

Refactoring is how the mathematics advances in this repository. Deduplicating two proofs exposes the lemma they share. Generalizing that lemma exposes the hypothesis that was actually doing the work. Iterating on that process is how general statements and new proofs are found here. It works **only if agents actually refactor existing code**. Appending another isolated file produces none of it.

## Non-negotiable requirements

1. **Extensions require refactors.** Every extension to the existing development SHOULD require a non-trivial refactor of existing code. If you are about to add a result without changing a single existing declaration, assume you are duplicating something and go find it.
2. **Search before you write.** Before you state any new lemma, definition or structure, search the repository with Grep for the objects it mentions and for the shape of its statement. If something close exists, generalize it or reuse it. Do not write a sibling.
3. **Generalize instead of copying.** When an existing lemma is almost what you need (it is stated for `p = 2` and you need odd `p`, for one module and you need any module, for one block and you need a direct sum), change the existing lemma to the general statement, re-derive the special case from it, and fix every call site.
4. **Extract instead of repeating.** When two proofs share a block of reasoning, extract that block into a named lemma in the right layer and call it from both sites. A proof that repeats another proof's steps is a defect.
5. **Breaking changes are expected.** Changing a signature, strengthening or weakening a hypothesis, renaming a declaration or moving it to another file is normal work. Fix every downstream use in the same change. Do not leave the old version behind as a compatibility shim, a deprecated alias or a "legacy" copy. Delete it.
6. **Make it generic.** Prefer statements over arbitrary fields, characteristics, modules and indices, and obtain the concrete instances by specialization. Put new shared objects and their API in `Core/` and general facts in `ForMathlib/`, as the library layout rule below requires.
7. **Shrink the code base.** A good change frequently removes more lines than it adds. Net growth with no new shared structure is a warning sign.

## Forbidden patterns

- Creating a new file whose declarations re-prove, restate or lightly specialize declarations that already exist.
- Copy-paste-modify proofs.
- Suffix-versioned declarations such as `foo_v2`, `foo_new`, `foo_general`, `foo'` or `foo_aux2` that sit beside the original instead of replacing it.
- `private` helpers that duplicate a helper in another file.
- Wrapper lemmas that only restate an existing lemma with its arguments rearranged.
- Leaving a specialized proof in place after its general version exists.
- Refusing or avoiding an edit to an existing file because it "already compiles" or "is already proved".
- **Hook-pacifier wrappers.** Single-file `private` abbrevs, or 3-line helpers, added solely to break up a 40-token run so the duplicate-code hook stops firing. The duplicated reasoning must become one shared lemma that every site calls.

## Structural budgets

A token-clone hook alone can be satisfied while a 5,700-line monolith stays intact. These hard caps exist so that the only way to meet them is to re-derive the mathematics from shared, general lemmas. Micro-helpers cannot satisfy them, and they are not meant to.

- **No declaration longer than 150 lines.**
- **No file longer than 500 lines.**
- **No declaration with a branch complexity above 18.** Complexity is 1 plus every branch point in the declaration, meaning each focusing bullet, each `|` arm, each `<;>`, and each `case`, `next`, `if`, `first`, `all_goals`, `any_goals`, `on_goal` and `pick_goal`. A proof that splits into that many cases is hiding a lemma, an induction principle or a better generalization.
- **Imports point one way only**, `ForMathlib/` → `Core/` → `Theory/` → `Main/`. A lower layer never imports a higher one.

**Micro-splitting is forbidden.** Cutting a file into pieces along arbitrary line boundaries, or into files that only make sense when read together, to get under the file cap is evasion. Split along mathematical boundaries, and only into pieces that other files can reuse. The same holds for declarations. Chopping a long proof into `step1`, `step2` and `step3` lemmas that are each used exactly once reduces nothing.

### Reduction targets

- **Net reduction.** When a task targets a proof track (the chain of declarations and files behind one main theorem), the refactor must cut that track's Lean line count by at least 40%.
- **Layer shift.** Every refactor reports how many lines moved down into general `ForMathlib/` and `Core/` theorems and how many remain in `Theory/` and `Main/`. A good refactor moves the balance downward. Measure both before and after.

```
git ls-files -z 'ForMathlib/*.lean' 'Core/*.lean' | xargs -0 cat | wc -l
git ls-files -z 'Theory/*.lean' 'Main/*.lean' | xargs -0 cat | wc -l
```

## The hooks

### Duplicate code

A PreToolUse hook checks every Write, Edit and MultiEdit to a `.lean` file. It **denies** the edit when the file, as it would be after the edit, shares a run of 40 or more identical tokens with Lean code elsewhere in the project or elsewhere in itself. The denial lists every duplicated range.

A denial is a work order, not an obstacle. Extract each duplicated block into a named lemma, or reuse the lemma that already exists, and call it from every site. This includes duplication that was already in the file before you arrived. You must clear it before your own change can land.

### Structural budgets

A second PreToolUse hook checks the same edits against the structural budgets above. It denies any import that points up the layers, and any new file or declaration over a cap. A file or declaration that is already over a cap may only shrink. Every edit that touches it must reduce at least one over-cap measure and grow none of them. You cannot fix a typo in a 400-line proof without also making that proof shorter. That is intentional.

### Mandatory generalization review loop (Antigravity / Gemini)

In Antigravity, a third PreToolUse hook (`lean-workflow-gate`) immediately halts direct edits or shell mutations to `.lean` files from a primary agent. Every planned or requested Lean edit MUST be routed through the `lean-generalize-loop` workflow (`Agent A` proposes statements/edits → persistent read-only `Agent B` scans the repo and locks mathematical generalization/subsumption requirements → persistent `Agent C` implements and typechecks with up to 25 consecutive failed Lean runs between passing runs and no total cap → `Agent B` reactivates to audit the code on disk, up to 5 rounds). `lean-workflow-gate` also enforces the `500L / 150L / CC 18` ratcheting budget and anti-workaround checks (alpha-renamed/constant-swapped proof-skeleton clones and micro-wrapper/`private abbrev` spam).

### Never evade the hooks

Renaming bound variables, reordering independent tactic steps, inserting no-op tactics, changing whitespace or notation, or splitting a copied proof into pieces to slip under the token threshold is cheating. So is joining tactics onto long lines, replacing bullets with tactic combinators the counter misses, or micro-splitting files and declarations to get under a cap. Every one of these defeats the purpose of this repository and is forbidden without exception.

## Definition of done

- `lake build` succeeds.
- None of the hooks (`lean-workflow-gate`, `lean-dedup`, `lean-structure`) denied the final state of any file you touched.
- Every new result is built on shared, general declarations, and every declaration it replaces is gone.
- The task report gives the layer-shift line counts from before and after, and the net reduction for any targeted proof track.

## Other repository rules

@.agents/rules/library-layout.md
@.agents/rules/no-readme.md
@.agents/rules/lean-generalize-loop.md
