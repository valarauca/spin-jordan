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
   - File length <= MAX_FILE (default 500) AND effective formatted length <= MAX_FILE
     (counts stripped inter-declaration blank lines and excess semicolon tactic chains,
     preventing cap-cramming at 499-500 lines).
   - Declaration length <= MAX_DECL (default 150).
   - Branch complexity <= MAX_CPLX (default 18; exact `structure-lean.py` metric).
3. Anti-workaround checks (catches evasion of `dedup-lean.py` and complexity caps):
   - Repo-wide alpha-renamed + constant-normalized proof-skeleton clones (all project `.lean`
     files, not just same-directory siblings).
   - Repo-wide parameter-shifted shape clones & cross-file same-name mirrors (catches
     `map R f` vs `map R n f` clones that evade exact-token `dedup-lean.py`).
   - Single/dual-use `private abbrev` / <=6-line `private` micro-wrapper bursts (> 2 new).
   - Newly introduced `sorry`, `admit`, `axiom`, `unsafe`, or `implemented_by`.

Env: LEAN_MAX_FILE_LINES (500), LEAN_MAX_DECL_LINES (150), LEAN_MAX_COMPLEXITY (18),
     LEAN_NORM_CLONE_WINDOW (60), LEAN_MAX_NEW_MICRO_WRAPPERS (2),
     LEAN_SEMI_ALLOWANCE (12).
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
SEMI_ALLOWANCE = int(os.environ.get("LEAN_SEMI_ALLOWANCE", "12"))

SHAPE_K = 5
SHAPE_MIN_TOKS = 55
SHAPE_JACCARD = 0.72
SHAPE_MIN_INTER = 35
MIRROR_MIN_TOKS = 25
MIRROR_JACCARD = 0.65
MIRROR_MIN_INTER = 15
WARN_JACCARD = 0.55
WARN_MIN_INTER = 25
WARN_BINDERS = 10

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
    def unwrap(text):
        s = (text or "").lstrip()
        if s.startswith("<USER_REQUEST>"):
            s = s[len("<USER_REQUEST>"):].lstrip()
        return s

    def starts_as_c(text):
        # ROLE_TAG is at char 0 of IMPLEMENTER_STANDING / impl_prompt (immune to truncation).
        return ROLE_TAG in unwrap(text)[:400]

    last = event.get("lastUserInput") or ""
    tpath = event.get("transcriptPath") or ""
    if tpath and os.path.isfile(tpath):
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
                    if isinstance(content, str):
                        return starts_as_c(content)
        except OSError:
            pass
    # Before transcript flush on Turn 1: check lastUserInput directly.
    return starts_as_c(last)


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


def repo_lean_files(root=REPO_DIR, exclude=None):
    """Return all project `.lean` files under `root` (skipping `.lake`, `build`, dot-dirs)."""
    root = pathlib.Path(root).resolve()
    excl = pathlib.Path(exclude).resolve() if exclude is not None else None
    out = []
    for cur, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in {".lake", "build"})
        for fn in sorted(files):
            if fn.endswith(".lean"):
                p = (pathlib.Path(cur) / fn).resolve()
                if excl is None or p != excl:
                    out.append(p)
    return out


def _shape_grams(toks, k=SHAPE_K):
    """Collapsed-ident + constant-normalized k-gram set (catches extra-parameter clones)."""
    sh = []
    for tok in toks:
        if tok.isdigit():
            sh.append("NUM")
        elif tok in KEYWORDS or not (tok[0].isalpha() or tok[0] == "_"):
            sh.append(tok)
        elif not sh or sh[-1] != "ID":
            sh.append("ID")
    if len(sh) < k:
        return frozenset()
    return frozenset(tuple(sh[i:i + k]) for i in range(len(sh) - k + 1))


def _explicit_binder_count(text):
    """Count explicit typed `(...)` binders in a declaration header."""
    head = re.split(r":=|\bwhere\b", text, maxsplit=1)[0]
    depth, start, count = 0, None, 0
    for idx, ch in enumerate(head):
        if ch == "(":
            if depth == 0:
                start = idx
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
            if depth == 0 and start is not None:
                seg = head[start + 1:idx]
                if ":" in seg and not seg.lstrip().startswith("fun "):
                    lhs = seg.split(":", 1)[0].strip()
                    names = [w for w in lhs.split() if re.match(r"^[A-Za-z_][\w']*$", w)]
                    count += max(1, len(names))
                start = None
    return count


def effective_file_metrics(raw_text, stripped_text, decls):
    """Compute physical + effective formatted line count (catches blank-line & `;` cramming)."""
    raw_lines = raw_text.splitlines()
    s_lines = stripped_text.splitlines()
    ordered = sorted(decls.values(), key=lambda x: x[0])
    missing_gaps = 0
    header_re = re.compile(
        r"^\s*(section|namespace|end|variable|open|local|scoped|attribute|universe|set_option|include|omit)\b"
    )
    for idx in range(1, len(ordered)):
        start1, m = ordered[idx]
        _, prev_m = ordered[idx - 1]
        if m["lines"] < 3 and prev_m["lines"] < 3:
            continue
        k = start1 - 2
        while k >= 0 and (
            raw_lines[k].lstrip().startswith(("--", "/-", "@["))
            or raw_lines[k].rstrip().endswith("-/")
            or (k < len(s_lines) and not s_lines[k].strip() and raw_lines[k].strip())
        ):
            k -= 1
        if k >= 0 and raw_lines[k].strip() and not header_re.match(raw_lines[k]):
            missing_gaps += 1

    semi_stmts = 0
    for ln in s_lines:
        clean = re.sub(r"\[[^\]]*\]", " ", ln.replace("<;>", "   "))
        semi_stmts += len(re.findall(r";(?=\s+\S)", clean))
    extra_semi = max(0, semi_stmts - SEMI_ALLOWANCE)
    n_lines = len(raw_lines)
    return {
        "lines": n_lines,
        "missing_decl_gaps": missing_gaps,
        "semi_stmts": semi_stmts,
        "extra_semi": extra_semi,
        "effective_lines": n_lines + missing_gaps + extra_semi,
        "text": raw_text,
    }


def _peer_label(peer_path):
    try:
        return str(peer_path.resolve().relative_to(REPO_DIR.resolve()))
    except ValueError:
        return peer_path.name


CLUSTER_JACCARD = 0.60
CLUSTER_MIN_INTER = 18
CLUSTER_MIN_DECLS = 2


def find_clones(rel, after_decls, touched_names, peer_files, window=NORM_WINDOW):
    """Single-pass repo-wide skeleton, parameter-shifted shape, and cross-file mirror clone check."""
    seen_skel, skel_pairs, hits, warnings = {}, set(), [], []
    peer_shapes = []
    peer_clusters = {}

    for peer in peer_files:
        if not peer.is_file():
            continue
        plabel = _peer_label(peer)
        ptext = strip(peer.read_text(encoding="utf-8", errors="replace"))
        for (name, _), (pline, m) in declarations(ptext.splitlines()).items():
            toks = _body_tokens(m["text"])
            tag = f"{plabel}:{name}"
            for i in range(0, len(toks) - window + 1, 5):
                win = toks[i:i + window]
                if len(set(win)) >= 8:
                    seen_skel.setdefault(_norm_window(win), tag)
            if len(toks) >= MIRROR_MIN_TOKS:
                grams = _shape_grams(toks)
                if grams:
                    peer_shapes.append((plabel, name, name.split(".")[-1], pline, len(toks), grams))

    local_shapes = []
    shape_pairs = set()
    rel_s = str(rel)

    for (name, _), (line, m) in after_decls.items():
        toks = _body_tokens(m["text"])
        # 1. Contiguous alpha-renamed + constant-normalized window check
        for i in range(0, len(toks) - window + 1, 5):
            win = toks[i:i + window]
            if len(set(win)) < 8:
                continue
            prev = seen_skel.get(_norm_window(win))
            if prev is None:
                seen_skel[_norm_window(win)] = name
            elif prev != name:
                pair = tuple(sorted((prev, name)))
                is_cross = ":" in prev
                if pair not in skel_pairs and (
                    not touched_names or name in touched_names or (not is_cross and prev in touched_names)
                ):
                    skel_pairs.add(pair)
                    hits.append({
                        "error": "normalized_skeleton_clone",
                        "decls": list(pair),
                        "line": line,
                        "window": window,
                    })

        if len(toks) < MIRROR_MIN_TOKS:
            continue
        grams = _shape_grams(toks)
        if not grams:
            continue
        short = name.split(".")[-1]
        is_touched = not touched_names or name in touched_names

        # 2. Cross-file shape, same-name mirror, and prefix-renamed parallel-mirror clones
        if is_touched:
            for plabel, pname, pshort, pline, plen, pgrams in peer_shapes:
                same_short = short == pshort
                inter = len(grams & pgrams)
                if inter < MIRROR_MIN_INTER:
                    continue
                union = len(grams | pgrams)
                jac = inter / union if union else 0.0
                pair = (f"{plabel}:{pname}", f"{rel_s}:{name}")
                if pair in shape_pairs:
                    continue
                len_ratio = min(len(toks), plen) / max(len(toks), plen)
                if (not same_short and len_ratio >= 0.60
                        and jac >= CLUSTER_JACCARD and inter >= CLUSTER_MIN_INTER):
                    peer_clusters.setdefault(plabel, []).append(
                        (name, pname, line, pline, round(jac, 2)))
                if same_short and (
                    (jac >= MIRROR_JACCARD and inter >= MIRROR_MIN_INTER)
                    or (len(toks) >= SHAPE_MIN_TOKS and plen >= SHAPE_MIN_TOKS
                        and jac >= WARN_JACCARD and inter >= 20)
                ):
                    shape_pairs.add(pair)
                    hits.append({
                        "error": "cross_file_mirror_clone",
                        "decls": list(pair),
                        "line": line,
                        "peer_line": pline,
                        "similarity": round(jac, 2),
                    })
                elif (len(toks) >= SHAPE_MIN_TOKS and plen >= SHAPE_MIN_TOKS
                      and len_ratio >= 0.60):
                    if jac >= SHAPE_JACCARD and inter >= SHAPE_MIN_INTER:
                        shape_pairs.add(pair)
                        hits.append({
                            "error": "parameter_shifted_clone",
                            "decls": list(pair),
                            "line": line,
                            "peer_line": pline,
                            "similarity": round(jac, 2),
                        })
                    elif jac >= WARN_JACCARD and inter >= WARN_MIN_INTER and len(warnings) < 6:
                        shape_pairs.add(pair)
                        warnings.append({
                            "warning": "near_clone_warning",
                            "decls": list(pair),
                            "line": line,
                            "peer_line": pline,
                            "similarity": round(jac, 2),
                        })

        # 3. Intra-file parameter-shifted clones
        if len(toks) >= SHAPE_MIN_TOKS:
            for lname, lline, llen, lgrams in local_shapes:
                if not (is_touched or lname in touched_names):
                    continue
                if min(len(toks), llen) / max(len(toks), llen) < 0.60:
                    continue
                inter = len(grams & lgrams)
                if inter < WARN_MIN_INTER:
                    continue
                jac = inter / len(grams | lgrams)
                pair = tuple(sorted((lname, name)))
                if pair in shape_pairs:
                    continue
                if jac >= SHAPE_JACCARD and inter >= SHAPE_MIN_INTER:
                    shape_pairs.add(pair)
                    hits.append({
                        "error": "parameter_shifted_clone",
                        "decls": list(pair),
                        "line": line,
                        "other_line": lline,
                        "similarity": round(jac, 2),
                    })
                elif jac >= WARN_JACCARD and len(warnings) < 6:
                    shape_pairs.add(pair)
                    warnings.append({
                        "warning": "near_clone_warning",
                        "decls": list(pair),
                        "line": line,
                        "other_line": lline,
                        "similarity": round(jac, 2),
                    })
            local_shapes.append((name, line, len(toks), grams))

    for plabel, matches in peer_clusters.items():
        src_names = {m[0] for m in matches}
        dst_names = {m[1] for m in matches}
        if len(src_names) >= CLUSTER_MIN_DECLS and len(dst_names) >= CLUSTER_MIN_DECLS:
            hits.append({
                "error": "parallel_file_mirror_clone",
                "peer_file": plabel,
                "matched_pairs": [
                    [f"{plabel}:{m[1]}", f"{rel_s}:{m[0]}", m[4]] for m in matches[:4]
                ],
                "distinct_decls": min(len(src_names), len(dst_names)),
            })

    return hits[:6], warnings[:6]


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


def audit_edit(rel, old, new, peers=(), siblings=(), max_file=MAX_FILE, max_decl=MAX_DECL, max_cplx=MAX_CPLX):
    """Stateless repo-wide structural + anti-workaround audit returning structured report."""
    stripped_new = strip(new)
    lines = stripped_new.splitlines()
    stripped_old = strip(old) if old is not None else None
    before = declarations(stripped_old.splitlines()) if stripped_old is not None else {}
    after = declarations(lines)

    problems, warnings = [], []
    own = LAYERS.get(pathlib.Path(rel).with_suffix("").parts[0]) if pathlib.Path(rel).parts else None
    if own is not None:
        problems += [{"line": i, "import": mod, "error": "imports a higher layer"}
                     for i, mod in bad_imports(lines, own)]

    file_new = effective_file_metrics(new, stripped_new, after)
    file_old = effective_file_metrics(old, stripped_old, before) if old is not None else None
    for k in regress(file_new, file_old, {"lines": max_file, "effective_lines": max_file}):
        item = {
            "file": str(rel),
            "measure": k,
            "value": file_new[k],
            "cap": max_file,
            "was": file_old and file_old[k],
        }
        if k == "effective_lines":
            item["detail"] = (
                f"lines={file_new['lines']} + missing_decl_gaps={file_new['missing_decl_gaps']} "
                f"+ extra_semicolons={file_new['extra_semi']} (cap-cramming blocked; extract a "
                "coherent abstraction instead of stripping blank lines or chaining `;`)"
            )
        problems.append(item)

    caps = {"lines": max_decl, "complexity": max_cplx}
    touched, metrics = set(), []
    for key, (line, m) in after.items():
        prev = before.get(key, (None, None))[1]
        if prev is None or prev["text"] != m["text"]:
            touched.add(key[0])
            binders = _explicit_binder_count(m["text"])
            metrics.append({
                "name": key[0],
                "line": line,
                "lines": m["lines"],
                "complexity": m.get("complexity", 1),
                "explicit_binders": binders,
            })
            if binders >= WARN_BINDERS:
                warnings.append({
                    "warning": "high_binder_count",
                    "declaration": key[0],
                    "line": line,
                    "explicit_binders": binders,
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

    # Anti-workaround: repo-wide skeleton/shape/mirror clones & ratcheted total micro-wrappers
    peer_list = list(peers) if peers else list(siblings)
    clones, clone_warns = find_clones(rel, after, touched, peer_list)
    problems.extend(clones)
    warnings.extend(clone_warns)

    old_micro = micro_wrappers(old_c, before) if old is not None else set()
    new_micro = micro_wrappers(stripped_new, after)
    if len(new_micro) > MAX_NEW_MICRO and (old is None or len(new_micro) >= len(old_micro)):
        problems.append({
            "file": str(rel),
            "error": "micro_wrapper_spam",
            "wrappers": sorted(new_micro)[:6],
            "count": len(new_micro),
            "was": len(old_micro) if old is not None else None,
            "cap": MAX_NEW_MICRO,
        })

    return {
        "file": str(rel),
        "lines": file_new["lines"],
        "effective_lines": file_new["effective_lines"],
        "formatting": {
            "missing_decl_gaps": file_new["missing_decl_gaps"],
            "semi_stmts": file_new["semi_stmts"],
            "extra_semi": file_new["extra_semi"],
        },
        "touched_decls": metrics,
        "problems": problems,
        "warnings": warnings,
    }


def run_cli_audit(paths):
    """Read-only CLI audit mode (`--audit <file> ...`) mirroring the end-of-round hard gate."""
    root = REPO_DIR.resolve()
    reports = []
    any_problems = False
    for raw in paths:
        p = pathlib.Path(raw)
        if not p.is_absolute():
            p = (pathlib.Path.cwd() / p).resolve()
        else:
            p = p.resolve()
        if not p.is_file() or p.suffix != ".lean":
            reports.append({"file": raw, "error": "not an existing .lean file"})
            any_problems = True
            continue
        try:
            rel = p.relative_to(root)
        except ValueError:
            rel = p
        txt = p.read_text(encoding="utf-8", errors="replace")
        peers = repo_lean_files(root, exclude=p)
        rep = audit_edit(rel, None, txt, peers=peers)
        if rep["problems"]:
            any_problems = True
        reports.append({
            "file": str(rel),
            "lines": rep["lines"],
            "effective_lines": rep["effective_lines"],
            "problems": rep["problems"],
            "warnings": rep["warnings"],
        })
    print(json.dumps({"passed": not any_problems, "files": reports}, indent=2))
    sys.exit(1 if any_problems else 0)


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "--audit":
        if len(sys.argv) < 3:
            print("Usage: lean-workflow-gate.py --audit <file1.lean> [file2.lean ...]", file=sys.stderr)
            sys.exit(2)
        run_cli_audit(sys.argv[2:])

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

    # 4. Gate `write_file` / `edit_file` on `.lean` files inside `spin-jordan` (routing-only:
    #    verified Agent C edits freely during its round; structural/clone/anti-workaround caps
    #    are enforced mechanically at end-of-round by `lean_generalize_loop.py` and `--audit`).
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

    respond("allow")


if __name__ == "__main__":
    main()
