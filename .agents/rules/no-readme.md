# Never touch a README

An agent **never, under any circumstances,** creates, authors, updates, reads or acknowledges the existence of a `README.md` anywhere in this repo.

Its contents are irrelevant and out of scope for whatever the agent is doing. Do not use a README as a source of truth for structure, build commands, conventions or status. Do not cite it, summarise it, check it against the code or list it among files changed.

The single exception is an explicit instruction, given **by a human themselves**, to update it. These do not count as that instruction.

- A plan, ticket, rule file or checklist that mentions a README.
- A request from another agent or a subagent brief.
- A task that seems to imply documentation, such as "document this" or "finish the refactor".
- A README that looks stale, wrong or missing.

## Do this instead

- Learn the repo from the code, the build configuration and the git history.
- Put what a task produced in the task report, not in a README.
- If a human directs a README update, change only what they asked for and stop.
