# Never run diff, awk, sed, python, python3 or uv in this repo

A PreToolUse hook denies any Bash or Monitor command that uses them, `git diff` included. This overrides the global rule to launch Python through `uv`. Read files with Read, search with Grep, and change them with Edit or Write. Do not work around the hook with another interpreter or a script file.
