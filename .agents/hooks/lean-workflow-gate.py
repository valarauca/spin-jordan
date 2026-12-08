#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# ///
"""Antigravity PreToolUse hook scoped to `spin-jordan` (stateless, zero caching).

Mirrors `structure-lean.py` and `dedup-lean.py` (reparses fresh on every call; no
cache files, no lease files, no persistent state) and enforces three gates on `spin-jordan`:

1. Mandatory `lean-generalize-loop` workflow gate:
   - Immediately denies direct `write_file`, `edit_file`, or mutating `run_command` calls
     targeting `.lean` files in `spin-jordan` unless the caller is a verified Agent C
     (`IMPLEMENTER_C` + active Reviewer B contract in its `USER_INPUT` prompt, never a
     `USER_EXPLICIT` primary conversation).
   - Denies `invoke_subagent` spoofing of `IMPLEMENTER_C` / `REVIEWER_B_CONTRACT` markers.
   - Requires explicit user confirmation (`force_ask`) before modifying `.agents/hooks*`.
2. Tightened structural budget (ratcheting, mirroring `structure-lean.py`):
   - One-way imports: ForMathlib -> Core -> Theory -> Main.
   - File length <= MAX_FILE (default 500).
   - Declaration length <= MAX_DECL (default 150).
   - Branch complexity <= MAX_CPLX (default 18; exact `structure-lean.py` metric).
3. Anti-workaround checks (catches evasion of `dedup-lean.py` and complexity caps):
   - Alpha-renamed + constant-normalized proof-skeleton clones (intra-file & siblings).
   - Single/dual-use `private abbrev` / <=6-line `private` micro-wrapper bursts (> 2 new).
   - Newly introduced `sorry`, `admit`, `axiom`, `unsafe`, or `implemented_by`.

Env: LEAN_MAX_FILE_LINES (500), LEAN_MAX_DECL_LINES (150), LEAN_MAX_COMPLEXITY (18),
     LEAN_NORM_CLONE_WINDOW (60), LEAN_MAX_NEW_MICRO_WRAPPERS (2).
"""
import json
import os
import pathlib
import re
import sys

REPO_DIR = pathlib.Path(__file__).resolve().parents[2]
PARENT_DIR = REPO_DIR.parent

MAX_FILE = int(os.environ.get("LEAN_MAX_FILE_LINES", "500"))
MAX_DECL = int(os.environ.get("LEAN_MAX_DECL_LINES", "150"))
MAX_CPLX = int(os.environ.get("LEAN_MAX_COMPLEXITY", "18"))
NORM_WINDOW = int(os.environ.get("LEAN_NORM_CLONE_WINDOW", "60"))
MAX_NEW_MICRO = int(os.environ.get("LEAN_MAX_NEW_MICRO_WRAPPERS", "2"))

WORKFLOW_SCRIPT = "/home/valarauca/.gemini/config/skills/lean-generalize-loop/scripts/lean_generalize_loop.py"
WORKFLOW_SKILL = "/home/valarauca/.gemini/config/skills/lean-generalize-loop/SKILL.md"
ROLE_TAG = "<LEAN_GENERALIZE_LOOP_ROLE>IMPLEMENTER_C</LEAN_GENERALIZE_LOOP_ROLE>"
CONTRACT_TAGS = ("<REVIEWER_B_CONTRACT ", "<REVIEWER_B_FEEDBACK ")

LAYERS = {"ForMathlib": 0, "Core": 1, "Theory": 2, "Main": 3}
TYPES = ("structure", "class", "inductive")
HEAD = re.compile(
    r"(?:@\[.*?\]\s*)*"
    r"(?:(?:(private|protected)|public|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|example|structure|class|inductive|opaque|axiom"
    r"|irreducible_def)\b(.*)")
NAME = re.compile(r"\s+([^\s:({\[⦃⟨]+)")
CONTINUATION = re.compile(r"\||termination_by\b|decreasing_by\b|deriving\b|where\b|:=")
IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)")
BRANCH = re.compile(
    r"^[ \t]*(?:[·.](?=\s)|\|)|<;>"
    r"|(?<![\w.'])(?:case|next|if|first|all_goals|any_goals|on_goal|pick_goal)(?![\w'])",
    re.M)

KEYWORDS = {
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
    "private", "protected", "noncomputable", "where", "with", "match", "if", "then", "else",
    "let", "have", "set", "in", "do", "return", "fun", "forall", "exists", "by", "show",
    "from", "calc", "at", "using", "rw", "simp", "simp_rw", "simp_only", "dsimp", "exact",
    "refine", "apply", "intro", "intros", "obtain", "rcases", "cases", "induction",
    "by_cases", "split_ifs", "fin_cases", "interval_cases", "change", "subst", "congr",
    "ext", "funext", "symm", "trans", "constructor", "left", "right", "rfl", "omega",
    "ring", "decide", "abel", "linarith", "nlinarith", "push_cast", "norm_num",
    "field_simp", "specialize", "generalize", "revert", "clear", "conv_lhs", "conv_rhs",
    "exfalso", "absurd", "contradiction", "by_contra", "rintro", "rwa", "simpa", "use",
    "classical", "haveI", "letI", "inferInstance", "Prop", "Type", "Sort",
}

HARMLESS_REDIR = re.compile(r"(?:\b\d*>&\d+|\b\d*>>?\s*/dev/null|&>>?\s*/dev/null)")
SHELL_WRITE = re.compile(
    r"(?:>>?|<<|\btee\b|\bsed\s+-i|\bperl\s+-[a-z]*i|\brm\b|\bmv\b|\bcp\b|\btruncate\b|"
    r"\bdd\b|\binstall\b|\bwrite_text\b|\bwrite_bytes\b|\bunlink\b|\bos\.remove\b|"
    r"\bshutil\.|\bopen\s*\([^)]*['\"][wax+])")
LEAN_TARGET = re.compile(r"(?:\.lean\b|(?:^|[\s/'\"])(?:ForMathlib|Core|Theory|Main)/)")
HOOK_PATH = re.compile(r"(?:\.agents/hooks\.json|\.agents/hooks/)")


def respond(decision, reason=None):
    print(json.dumps({"decision": decision} | ({"reason": reason} if reason else {})))
    sys.exit(0)


def under(path, root):
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def strip(text):
    """Text with comments and string literals blanked out, line structure kept."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth and text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(re.sub(r"[^\n]", " ", text[i:j + 1]))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def is_implementer_c(event):
    """Stateless verification that this conversation is Agent C inside `lean-generalize-loop`."""
    def has_contract(text):
        return bool(text) and ROLE_TAG in text and any(t in text for t in CONTRACT_TAGS)

    def looks_primary(text):
        return "<USER_REQUEST>" in (text or "")

    last = event.get("lastUserInput") or ""
    tpath = event.get("transcriptPath") or ""
    if tpath and os.path.isfile(tpath):
        saw_user_input = False
        has_role = False
        has_review = False
        try:
            with open(tpath, encoding="utf-8", errors="replace") as f:
                for line in f:
                    if not line.strip():
                        continue
                    try:
                        entry = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if entry.get("type") != "USER_INPUT":
                        continue
                    content = entry.get("content") or ""
                    if not isinstance(content, str):
                        continue
                    if not saw_user_input:
                        saw_user_input = True
                        if entry.get("source") == "USER_EXPLICIT" or looks_primary(content):
                            return False
                        if not content.lstrip().startswith(ROLE_TAG):
                            return False
                        has_role = True
                    if any(t in content for t in CONTRACT_TAGS):
                        has_review = True
            if saw_user_input:
                return has_role and (has_review or any(t in last for t in CONTRACT_TAGS))
        except OSError:
            pass
    # Step 0 before transcript flush: require lastUserInput itself to carry role + Reviewer B contract
    return (not looks_primary(last)) and last.lstrip().startswith(ROLE_TAG) and has_contract(last)


def bad_imports(lines, own):
    out = []
    for i, line in enumerate(lines, 1):
        m = IMPORT.match(line)
        if m:
            out += [(i, mod) for mod in m.group(1).split()
                    if LAYERS.get(mod.split(".")[0], -1) > own]
    return out


def declarations(lines):
    """{(name, occurrence): (first line, measures)} mirroring `structure-lean.py`."""
    out, seen = {}, {}
    for i, line in enumerate(lines):
        m = HEAD.match(line)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or lines[j][0].isspace()
                                  or CONTINUATION.match(lines[j])):
            j += 1
        while j > i + 1 and not lines[j - 1].strip():
            j -= 1
        text = "\n".join(lines[i:j])
        vis, kind, rest = m.group(1) or "public", m.group(2), m.group(3)
        measures = {"lines": j - i, "text": text, "vis": vis, "kind": kind}
        if kind not in TYPES:
            measures["complexity"] = 1 + len(BRANCH.findall(text))
        n = NAME.match(rest)
        name = n.group(1) if n else line.strip()
        k = seen.get(name, 0)
        seen[name] = k + 1
        out[(name, k)] = (i + 1, measures)
    return out


def regress(new, old, caps):
    """Measures over their cap that the edit introduced or failed to shrink."""
    over = [k for k in caps if k in new and new[k] > caps[k]]
    if not over or (old is not None and old["text"] == new["text"]):
        return []
    if (old is None or any(new[k] > old.get(k, 0) for k in over)
            or not any(new[k] < old.get(k, 0) for k in over)):
        return over
    return []


def _body_tokens(text):
    m = re.search(r":=|\bwhere\b", text)
    body = text[m.end():] if m else ""
    return re.findall(r"[A-Za-z_][\w\x27]*|\d+|[^\s\w]", body)


def _norm_window(win):
    ids, out = {}, []
    for tok in win:
        if tok.isdigit():
            out.append("NUM")
        elif tok in KEYWORDS or not (tok[0].isalpha() or tok[0] == "_"):
            out.append(tok)
        else:
            out.append(ids.setdefault(tok, f"I{len(ids)}"))
    return tuple(out)


def skeleton_clones(after_decls, touched_names, siblings, window=NORM_WINDOW):
    """Detect alpha-renamed / constant-normalized proof clones across decls & sibling files."""
    seen, pairs, hits = {}, set(), []
    for sib in siblings:
        if not sib.is_file():
            continue
        for (name, _), (_, m) in declarations(strip(sib.read_text(encoding="utf-8", errors="replace")).splitlines()).items():
            toks = _body_tokens(m["text"])
            label = f"{sib.name}:{name}"
            for i in range(0, len(toks) - window + 1, 5):
                win = toks[i:i + window]
                if len(set(win)) >= 8:
                    seen.setdefault(_norm_window(win), label)
    for (name, _), (line, m) in after_decls.items():
        toks = _body_tokens(m["text"])
        for i in range(0, len(toks) - window + 1, 5):
            win = toks[i:i + window]
            if len(set(win)) < 8:
                continue
            prev = seen.get(_norm_window(win))
            if prev is None:
                seen[_norm_window(win)] = name
            elif prev != name:
                pair = tuple(sorted((prev, name)))
                is_cross = ":" in prev
                if pair not in pairs and (not touched_names or name in touched_names or (not is_cross and prev in touched_names)):
                    pairs.add(pair)
                    hits.append({
                        "error": "normalized_skeleton_clone",
                        "decls": list(pair),
                        "line": line,
                        "window": window,
                    })
                    if len(hits) >= 5:
                        return hits
    return hits


def micro_wrappers(stripped_text, decls):
    """Single/dual-use private abbrevs or <=6-line private helpers."""
    out = set()
    for (name, _), (_, m) in decls.items():
        if m["vis"] != "private":
            continue
        if m["kind"] == "abbrev" or m["lines"] <= 6:
            short = name.split(".")[-1]
            if len(re.findall(rf"(?<![\w\x27]){re.escape(short)}(?![\w\x27])", stripped_text)) <= 3:
                out.add(name)
    return out


def audit_edit(rel, old, new, siblings=(), max_file=MAX_FILE, max_decl=MAX_DECL, max_cplx=MAX_CPLX):
    """Stateless structural + anti-workaround audit returning structured report."""
    stripped_new = strip(new)
    lines = stripped_new.splitlines()
    stripped_old = strip(old) if old is not None else None
    before = declarations(stripped_old.splitlines()) if stripped_old is not None else {}
    after = declarations(lines)

    problems = []
    own = LAYERS.get(pathlib.Path(rel).with_suffix("").parts[0]) if pathlib.Path(rel).parts else None
    if own is not None:
        problems += [{"line": i, "import": mod, "error": "imports a higher layer"}
                     for i, mod in bad_imports(lines, own)]

    file_new = {"lines": len(new.splitlines()), "text": new}
    file_old = {"lines": len(old.splitlines()), "text": old} if old is not None else None
    problems += [{"file": str(rel), "measure": k, "value": file_new[k], "cap": max_file,
                  "was": file_old and file_old[k]}
                 for k in regress(file_new, file_old, {"lines": max_file})]

    caps = {"lines": max_decl, "complexity": max_cplx}
    touched, metrics = set(), []
    for key, (line, m) in after.items():
        prev = before.get(key, (None, None))[1]
        if prev is None or prev["text"] != m["text"]:
            touched.add(key[0])
            metrics.append({
                "name": key[0],
                "line": line,
                "lines": m["lines"],
                "complexity": m.get("complexity", 1),
            })
        problems += [{"declaration": key[0], "line": line, "measure": k, "value": m[k],
                      "cap": caps[k], "was": prev and prev.get(k)}
                     for k in regress(m, prev, caps)]

    # Forbidden proof shortcuts (newly introduced)
    old_c = stripped_old or ""
    for kw in ("sorry", "admit", "unsafe", "implemented_by"):
        if len(re.findall(rf"\b{kw}\b", stripped_new)) > len(re.findall(rf"\b{kw}\b", old_c)):
            problems.append({"file": str(rel), "error": f"introduces forbidden `{kw}`"})
    if (len(re.findall(r"^\s*(?:private\s+)?axiom\b", stripped_new, re.M))
            > len(re.findall(r"^\s*(?:private\s+)?axiom\b", old_c, re.M))):
        problems.append({"file": str(rel), "error": "introduces new `axiom`"})

    # Anti-workaround: normalized skeleton clones & micro-wrapper bursts
    clones = skeleton_clones(after, touched, siblings)
    problems.extend(clones)

    old_micro = micro_wrappers(old_c, before) if old is not None else set()
    added_micro = sorted(micro_wrappers(stripped_new, after) - old_micro)
    if len(added_micro) > MAX_NEW_MICRO:
        problems.append({
            "file": str(rel),
            "error": "micro_wrapper_spam",
            "added": added_micro[:6],
            "count": len(added_micro),
            "cap": MAX_NEW_MICRO,
        })

    return {
        "file": str(rel),
        "lines": file_new["lines"],
        "touched_decls": metrics,
        "problems": problems,
    }


def main():
    event = json.load(sys.stdin)
    tool = event["toolCall"]["name"]
    args = event["toolCall"]["args"]
    cwd = pathlib.Path(event["cwd"])

    # 1. Block forging Agent C markers via invoke_subagent
    if tool == "invoke_subagent":
        prompt = args.get("Prompt") or ""
        if ROLE_TAG in prompt or any(t in prompt for t in CONTRACT_TAGS):
            respond("deny", json.dumps({
                "error": "WORKFLOW GATE: cannot forge `IMPLEMENTER_C` via `invoke_subagent`. "
                         f"Use `run_workflow` with `{WORKFLOW_SCRIPT}`."
            }))
        respond("allow")

    # 2. Protect hook configs/scripts from silent modification
    raw_path = args.get("Path") or ""
    cmd = args.get("CommandLine") or ""
    cmd_clean = HARMLESS_REDIR.sub("", cmd)
    if tool in ("write_file", "edit_file") and raw_path:
        p = (cwd / raw_path).resolve()
        if HOOK_PATH.search(str(p)) and (under(p, REPO_DIR) or under(p, PARENT_DIR)):
            respond("force_ask", f"Modifying hook file `{p}` requires explicit user confirmation.")
    if tool == "run_command" and HOOK_PATH.search(cmd) and SHELL_WRITE.search(cmd_clean):
        respond("force_ask", "Shell command modifies `.agents/hooks`; user confirmation required.")

    # 3. Halt direct shell mutations of `.lean` files in `spin-jordan` outside Agent C
    if tool == "run_command":
        touches_repo = under(cwd, REPO_DIR) or str(REPO_DIR) in cmd or "spin-jordan" in cmd
        if touches_repo and SHELL_WRITE.search(cmd_clean) and LEAN_TARGET.search(cmd):
            if not is_implementer_c(event):
                respond("deny", json.dumps({
                    "error": "WORKFLOW GATE HALTED: direct shell mutation of `.lean` files in "
                             "`spin-jordan` is forbidden. Route every Lean edit through "
                             f"`lean-generalize-loop` (`run_workflow` with `{WORKFLOW_SCRIPT}`; "
                             f"see `{WORKFLOW_SKILL}`)."
                }))
        respond("allow")

    # 4. Gate `write_file` / `edit_file` on `.lean` files inside `spin-jordan`
    if tool not in ("write_file", "edit_file") or not raw_path:
        respond("allow")
    path = (cwd / raw_path).resolve()
    if path.suffix != ".lean" or not under(path, REPO_DIR):
        respond("allow")

    if not is_implementer_c(event):
        respond("deny", json.dumps({
            "error": "WORKFLOW GATE HALTED: direct edits to `.lean` files in `spin-jordan` are "
                     "forbidden. Route every Lean edit through `lean-generalize-loop` via "
                     f"`run_workflow` with ScriptPath=`{WORKFLOW_SCRIPT}` (see `{WORKFLOW_SKILL}`)."
        }))

    old = path.read_text(encoding="utf-8") if path.exists() else None
    if tool == "write_file":
        new = (old or "") + args["Content"] if args.get("Append") else args["Content"]
    elif old is not None and args["Target"] in old:
        new = old.replace(args["Target"], args["Replacement"], 1)
    else:
        respond("allow")

    rel = path.relative_to(REPO_DIR)
    siblings = [p for p in sorted(path.parent.glob("*.lean")) if p.resolve() != path] if path.parent.is_dir() else []
    rep = audit_edit(rel, old, new, siblings=siblings)
    if rep["problems"]:
        respond("deny", json.dumps({
            "error": (
                f"QUALITY / ANTI-WORKAROUND ERROR in {rel}: violates structural budget "
                f"(file <= {MAX_FILE}L, decl <= {MAX_DECL}L, complexity <= {MAX_CPLX}, "
                "one-way layers, ratcheting) or anti-workaround checks (no renamed/constant-swapped "
                "clones, no micro-wrapper spam, no sorry/axiom). Generalize the mathematics instead."
            ),
            "problems": rep["problems"],
        }))
    respond("allow")


if __name__ == "__main__":
    main()
