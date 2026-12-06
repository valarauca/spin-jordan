# A branch carries several commits, one per stage

Work on a branch is not one commit. Each stage of the work gets its own commit, in this order.

1. **Make it work, or don't.** The initial work, committed as it stands when the refactor and implementation stop. It may be broken. A broken first commit is a valid first commit.
2. **Review it.** The review reads the first commit. Nothing is polished before review.
3. **Have it work.** The changes the review calls for, and the repairs that make the branch build.
4. **Condense it.** Style, nits and shortening, after the work is correct and reviewed.
5. **Merge.**

## Do this instead

- Commit the first stage as soon as the work stops, working or not. Do not hold it back until it is clean.
- Keep condensing out of the earlier stages. Shortening a proof before review spends hours on code the review may throw away.
- When a stage does not apply, skip it. Do not fold two stages into one commit.
