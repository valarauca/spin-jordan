# Git is an engineering tool, not only a checkpoint

Existing code is not an immutable relic. That includes Lean code and finished mathematical proofs. It is safe to edit them, generalize them, replace them and delete them, because git keeps every earlier version.

- Old code is preserved in the git history. It does not have to stay in the tree as an artifact.
- An old copy can be summoned back from the history at any time.
- One branch per experiment. The branch is the isolation, so the work on it can change anything.
- A proof that compiled yesterday is still only code. If a better structure needs it changed, change it.

## Do this instead

- When existing code is in the way, edit it or delete it. Do not work around it, wrap it or add a parallel version next to it.
- When you want the old version for reference, read it from history. Do not keep a copy in the tree.
- When you are unsure whether a deletion is safe, remember that it is recoverable, and make it.

## Summoning old code

```
git show <commit>:<path>
git log --oneline -- <path>
git log -S '<name>' --oneline
git log --diff-filter=D --name-only --oneline
```

The first prints a file as it was at a commit. The second lists the commits that touched a path, including one that deleted it. The third finds the commits that added or removed a name. The fourth lists deleted files.
