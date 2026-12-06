# How to test a theory

An experiment tests a theory by implementing it. It is a different operation from a refactor, but the two overlap heavily. An experiment may well require a non-trivial refactor, a generalization, or the supplanting of existing core theorems.

When a larger, sweeping theory comes along, it should trigger a deep refactor and generalization of core as part of its initial test. This is preferred, for two reasons.

- It fleshes out the conflicts and problems that arise when the theory is wrong.
- It keeps the core and theorem structure generalizing and improving, which reflects a better understanding of the problem.

## Workflow when the theory works

1. Start from the theory.
2. Branch.
3. Refactor and implement, following `how-to-refactor.md`. No existing code is immutable. The old system is subsumed, deleted or refactored heavily if necessary.
4. Repair and clean up.
5. Commit the initial work.
6. Adversarial review of the mathematics.
7. On success, small edits only (style, nits).
8. Merge.

## Workflow when the system is found unworkable

1. Start from the theory.
2. Branch.
3. Refactor and implement, as above.
4. The system is found unworkable. Stop there.
5. Commit the broken code.
6. Review the refactor in a structural, mathematical and generalization sense. Is this an improvement even though nothing was proved? Did we learn something?
7. If no, stop. If yes, repair the branch so that it builds, then merge.

## Two separate evaluations

What is merged depends on the outcome of the adversarial review, on abandoning the theory due to conflicts, or on both. The two items are evaluated separately.

- The theory is judged on mathematical rigor and logical outcome.
- The refactor is judged as a code improvement together with its mathematical generalization.

A dead theory may still contribute a meaningful refactor or a partial generalization, even when its headline work fails. A failed theory or a new proof barrier may still improve the structure of `Core/`.

## Do this instead

- Do not build the theory in a separate file with private copies of shared code. Change the shared code.
- Do not hide an unworkable result by weakening statements until something compiles. Commit the broken state and send it to review.
