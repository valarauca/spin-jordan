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

## The duplicate-code hook

A PreToolUse hook checks every Write, Edit and MultiEdit to a `.lean` file. It **denies** the edit when the file, as it would be after the edit, shares a run of 40 or more identical tokens with Lean code elsewhere in the project or elsewhere in itself. The denial lists every duplicated range.

A denial is a work order, not an obstacle. Extract each duplicated block into a named lemma, or reuse the lemma that already exists, and call it from every site. This includes duplication that was already in the file before you arrived. You must clear it before your own change can land.

**Never evade the hook.** Renaming bound variables, reordering independent tactic steps, inserting no-op tactics, changing whitespace or notation, or splitting a copied proof into pieces to slip under the token threshold is cheating. It defeats the purpose of this repository and is forbidden without exception.

## Definition of done

- `lake build` succeeds.
- The hook reports no duplicated code for any file you touched.
- Every new result is built on shared, general declarations, and every declaration it replaces is gone.

## Other repository rules

@.agents/rules/library-layout.md
@.agents/rules/no-readme.md
