#!/usr/bin/env python3
"""Checks that every theorem named in the comparator configurations depends only on the three standard axioms, in the library. Needs a build of
SinkhornGradientFlow."""
import json, re, subprocess, sys, tempfile
from pathlib import Path
LEAN = Path(__file__).resolve().parents[1]; STANDARD = {"propext", "Classical.choice", "Quot.sound"}
names = sorted({n for p in (LEAN / "SinkhornGradientFlowComparator").glob("*/comparator.json") for n in json.loads(p.read_text("utf8"))["theorem_names"]})
with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as probe:
    # the root file does not import the counterexample to the printed last sentence of Proposition C.11
    probe.write("import SinkhornGradientFlow\nimport SinkhornGradientFlow.Erratum.FirstContact\n" + "".join(f"#print axioms {n}\n" for n in names)); probe.flush()
    run = subprocess.run(["lake", "env", "lean", probe.name], cwd=LEAN, capture_output=True, text=True)
out = " ".join(run.stdout.split()); bad = bool(run.returncode) or not names
for n in names:
    m = re.search(rf"'{re.escape(n)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    ax = set(filter(None, (m.group(1) or "").split(", "))) if m else None
    if ax is None or not ax <= STANDARD: bad = True; print("FAIL", n, ax)
if run.returncode: print(run.stdout[-2000:], run.stderr[-2000:])
print(f"check-axioms: {'FAIL' if bad else 'PASS'} ({len(names)} theorems)"); sys.exit(bad)
