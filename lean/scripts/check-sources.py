#!/usr/bin/env python3
"""Quick checks of the text of the sources, without a build. Exit status 0 if everything passes. They do not replace the build,
check-axioms.py and `lake comparator`, which check the terms and the proofs.

1. Every Lean file is a module of at most 10,000 lines. Outside the Challenges there is no `sorry`, axiom, `native_decide`, metaprogram
   (except one abbreviation for tactics, named below) or option that weakens the kernel.
2. Every Challenge has at most 1,000 lines and 100 KiB, imports only Mathlib and Tau Ceti, and sets the option `backward.proofsInPublic` like
   lakefile.toml. Every definition in it has a docstring. Every declaration is one of the library, word for word (comments aside); the only
   command that runs code is the line RESET below; its
   theorems are exactly the names in comparator.json, and all but the two in RFL end with `sorry`. Every Solution consists of imports only.
3. Every declaration that docs/CORRESPONDENCE.md links to is in the group that the table names, as recorded in scripts/targets.json.
4. The definitions and statements that the author approved have the hashes in scripts/approved.json. These hashes were computed from the approved
   text, except that of `code_rank`, where the library leaves out the type of one implicit argument.
5. The files of paper/ have the recorded hashes, and every relative link in the documents leads to a file (and, for Lean, to the line of the name)."""
import hashlib, json, re, sys
from pathlib import Path
sys.dont_write_bytecode = True
from lean_text import blank, commands, digest, full, statement
LEAN = Path(__file__).resolve().parents[1]; ROOT = LEAN.parent; LIB = "SinkhornGradientFlow"; CMP = LIB + "Comparator"
FORBIDDEN = re.compile(r"(?<![\w.])(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|opaque|bv_decide|run_cmd|run_tac|macro|macro_rules|"
    r"elab|elab_rules|initialize|syntax|run_meta|run_elab|simproc|simproc_decl|declare_syntax_cat|by_elab|#eval|#exit)(?![\w'])|"
    r"(?<!\w)(?:sorryAx|skipKernelTC|(?:of)?[rR]educe(?:Bool|Nat)|trustCompiler)(?![\w'])|\+native\b|\bnative\s*:=")
OPTIONS = {"maxHeartbeats", "synthInstance.maxHeartbeats", "maxRecDepth", "maxSynthPendingDepth"}   # limits of the search only
# the one command that a Challenge may run: it empties the cache of helper proofs, see docs/VERIFICATION.md
RESET = "run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}"
# lines of a Challenge that only make Lean choose the same helper names and instances as in the files of the library, see docs/VERIFICATION.md
RFL = ("SGF.Arr.dg_apply", "SGF.Arr.dgL_apply")   # proved by `rfl` in the Challenge too, see docs/VERIFICATION.md
HELP = re.compile(rf"(?m)^(?:{re.escape(RESET)}|set_option bootstrap\.genMatcherCode false in|attribute \[-instance\] (?:SGF\.fact12|SGF\.instIsProbabilityMeasureProdOptimalPlan_1|IsModuleTopology\.toContinuousSMul LocallyConvexSpace\.toPolynormableSpace InnerProductSpace\.toNormedSpace|InnerProductSpace\.toNormedSpace) in|attribute \[local instance 1001\] PolynormableSpace\.continuousSMul in)\n")
# the one macro: an abbreviation for a sequence of ordinary tactics in one file
MACRO = (f"{LIB}/Slow/PolyLog.lean", 'macro "pl" : tactic => `(tactic| repeat')
errors = []; fail = errors.append
def main():
    files = sorted(p for p in LEAN.rglob("*.lean") if ".lake" not in p.relative_to(LEAN).parts); lib = {}; where = {}
    for p in files:
        name = p.relative_to(LEAN).as_posix(); t = p.read_text("utf8"); b = blank(t); ch = re.fullmatch(rf"{CMP}/\w+/Challenge\.lean", name)
        if p.is_symlink() or not b.lstrip().startswith("module\n") or b"\r" in p.read_bytes(): fail(f"{name}: not a plain module")
        if t.count("\n") > 10000: fail(f"{name}: more than 10,000 lines")
        if name == MACRO[0]: b = b.replace(b[t.index(MACRO[1]):][:5], "     ", 1) if t.count("macro") == 1 else b
        if ch: b = HELP.sub("", b)
        for m in FORBIDDEN.finditer(b):
            if not (ch and m.group() == "sorry"): fail(f"{name}: `{m.group()}`")
        for o in re.findall(r"\bset_option\s+(\S+)", b):
            if o not in OPTIONS and not o.startswith("linter.") and not (ch and o == "backward.proofsInPublic"): fail(f"{name}: option {o}")
        if not name.startswith(CMP + "/"):
            for c in full(commands(t)):
                if c["kind"] == "decl" and c["full"] and not c["private"]:
                    n = c["full"]
                    if n in lib: fail(f"{n} is declared twice")
                    lib[n] = c; where[n] = name
    approved = json.loads((LEAN / "scripts/approved.json").read_text("utf8"))
    for n, h in approved.items():
        if n not in lib or digest(lib[n]) != h: fail(f"{n} is not the approved text")
    targets = json.loads((LEAN / "scripts/targets.json").read_text("utf8")); total = 0; stated = {}
    for d in sorted((LEAN / CMP).iterdir()):
        raw = (d / "Challenge.lean").read_text("utf8"); t = HELP.sub("", raw); b = blank(t); g = d.name
        if raw.count("\n") > 1000 or len(raw.encode()) > 102400: fail(f"{g}: Challenge too large")
        if {m.split(".")[0] for m in re.findall(r"^(?:public )?import (\S+)", b, re.M)} - {"Mathlib", "TauCeti"}: fail(f"{g}: imports of the Challenge")
        if b.count("\nset_option backward.proofsInPublic true\n") != 1: fail(f"{g}: option")
        holes = []; proved = 0
        for c in full(commands(t)):
            if c["kind"] != "decl": continue
            n = c["full"]; th = c["word"] in ("theorem", "lemma")
            if n is None:   # an instance without a name: its text has to occur in the library
                if not any(statement(c) == statement(x) for x in unnamed(files)): fail(f"{g}: an instance without a name differs")
                continue
            if n not in lib: fail(f"{g}: {n} is not in the library"); continue
            if statement(c) != statement(lib[n]): fail(f"{g}: {n} differs from the library")
            if th:
                holes.append(n)
                if n in RFL and all(blank(x["text"]).rstrip().endswith(":= rfl") for x in (c, lib[n])): proved += 1
                elif not blank(c["text"]).endswith(":= by sorry"): fail(f"{g}: the end of {n}")
            elif "/--" not in c["text"]: fail(f"{g}: {n} has no docstring")
            stated.setdefault(n, set()).add(g)
        if len(re.findall(r"\bsorry\b", b)) != len(holes) - proved: fail(f"{g}: `sorry` outside a theorem")
        conf = json.loads((d / "comparator.json").read_text("utf8"))
        if conf != {"challenge_module": f"{CMP}.{g}.Challenge", "solution_module": f"{CMP}.{g}.Solution", "theorem_names": holes,
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}: fail(f"{g}: comparator.json")
        s = blank((d / "Solution.lean").read_text("utf8")).split(); imp = [w for w in s if w.startswith(LIB + ".")]
        if s != ["module"] + [w for m in imp for w in ("public", "import", m)]: fail(f"{g}: Solution contains more than imports")
        for n in holes:
            if n in where and where[n][:-5].replace("/", ".") not in imp: fail(f"{g}: Solution does not import {n}")
        if sum(1 for n in targets if targets[n] == g) == 0: fail(f"{g}: no target")
        total += len(holes); print(f"{g}: {len(holes)} theorems")
    for n, g in targets.items():
        if g not in stated.get(n, ()): fail(f"{n} is not in the group {g}")
    linked = set()
    for doc in [ROOT / "README.md", ROOT / "paper/README.md", LEAN / "third_party/README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        t = doc.read_text("utf8")
        for lab, url in re.findall(r"\[([^\]]*)\]\(([^)\s]+)\)", t):
            if url.startswith(("http", "#", "mailto")): continue
            f, _, a = url.partition("#"); p = (doc.parent / f).resolve()
            if not p.exists(): fail(f"{doc.name}: {url}"); continue
            if f.endswith(".lean") and re.fullmatch(r"L\d+", a):
                n = lab.strip("`"); l = p.read_text("utf8").split("\n")[int(a[1:]) - 1]
                if not re.search(rf"(?<![\w']){re.escape(n.split('.')[-1])}(?![\w'])", l): fail(f"{doc.name}: {url} is not the line of {n}")
                if doc.name == "CORRESPONDENCE.md": linked.add(n)
    if {x.removeprefix("SGF.") for x in targets} != {x.removeprefix("SGF.") for x in linked}: fail(f"targets.json and CORRESPONDENCE.md differ: {sorted({x.removeprefix('SGF.') for x in targets} ^ {x.removeprefix('SGF.') for x in linked})[:10]}")
    for l in (ROOT / "paper/SHA256SUMS").read_text().splitlines():
        h, f = l.split()
        if hashlib.sha256((ROOT / "paper" / f).read_bytes()).hexdigest() != h: fail(f"paper/{f}: wrong hash")
    for e in errors: print("FAIL", e)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} Lean files, {len(lib)} declarations, {len(approved)} approved, {len(targets)} mapped, {total} theorems in the groups)")
    return bool(errors)
def unnamed(files, memo=[]):
    if not memo: memo += [c for p in files if CMP not in p.parts for c in full(commands(p.read_text("utf8"))) if c["kind"] == "decl" and not c["full"]]
    return memo
sys.exit(main())
