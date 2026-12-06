# How to refactor

A refactor is done in two phases. First make every change you believe is needed. Then repair and clean up. It is never done by keeping the build green after each edit.

## The phases

1. Survey. Read the code you will change and search the repo and its dependencies for what already exists.
2. Design. Write down the end state: the statements to add, change and delete, and the files touched.
3. Refactor. Make all of the code changes the design needs, with no compiler runs in between. No existing code is immutable. The old system is subsumed, deleted or refactored heavily where the design calls for it.
4. Repair and clean up. Compile for the first time only now. Fix errors from the lowest layer upward.
5. Commit and report. List what was added, what was deleted and which statement made each deletion redundant. Give the Lean line count before and after.

## Never work always-green

- Do not compile after each edit, each file or each layer during phase 3.
- Do not keep an old version alive so that the build keeps passing.
- Do not port piece by piece with both systems building side by side.

## Removing redundant code is part of the initial job

Deleting redundant code happens in phase 3 with the other edits. It is not a later pass.

Code is redundant when the repo states and proves the same or stronger facts without it. This holds however it became redundant: replaced, subsumed, encapsulated, generalized, specialized, wrapped, inlined, moved, renamed or left without a caller. It holds whatever it is: a definition, theorem, lemma, instance, notation, file, import or check.

- Nothing redundant is kept as an alias, a deprecation stub, a compatibility wrapper, a commented-out block or a reference copy. Git history is the archive.
- No name, label or status exempts code from this.
- Doubt is not a reason to keep. Put a doubtful case in the report as a question.

## Do this instead

- If repair shows the design does not work, stop. Do not patch around it by bringing back deleted code, weakening a statement or adding `sorry`. Commit the state you have and report what failed.
- If phase 3 turns out larger than the design said, extend the design and keep going. Do not fall back to compiling as you go.
