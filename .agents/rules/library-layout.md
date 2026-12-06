# Keep a strict one-way library layout

Spikes, helpers, barriers and main theorems do not mix in one flat library. The project is split into strict one-way layers. Each layer is its own `[[lean_lib]]` in `lakefile.toml`.

- `ForMathlib/`: General lemmas missing from Mathlib (linear algebra, exterior and symmetric powers, finite fields, combinatorics). Never bury a general lemma as a private helper inside a theorem file. Other files and future agents will never find it and will re-prove it.
- `Core/`: Canonical bundled mathematical objects, morphisms, equivalences, operations, and their `@[simp]` and `@[ext]` API. No paper-specific or spike-specific theorems live here.
- `Theory/` → `Main/`: Organized by mathematical subject and dependency DAG, never by conversation, date, ticket or spike name. Files here are thin clients of `ForMathlib/` and `Core/`.

Imports point one way only. `ForMathlib/` imports nothing from this repo. `Core/` imports `ForMathlib/`. `Theory/` and `Main/` import `Core/` and `ForMathlib/`.

There is no exploratory or scratch library. Unfinished work lives on a git branch. A proved barrier or counterexample is a result, and it goes in `Theory/` under its subject.

## Do this instead

- When a theorem file needs a general lemma, write it in `ForMathlib/` and import it.
- When a theorem file needs a new object or a more general form of an existing one, change `Core/` and import it.
- When a file would be named after a ticket, a date, a session or a spike, name it after the mathematics it contains.

## Check

Lake does not stop one `lean_lib` from importing another in the same package, so check the direction directly.

```
git grep -nE '^(public )?import (Core|Theory|Main)\b' -- 'ForMathlib/'
git grep -nE '^(public )?import (Theory|Main)\b' -- 'Core/'
```

Both commands print nothing when the layout holds.
