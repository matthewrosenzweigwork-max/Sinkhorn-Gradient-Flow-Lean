#!/usr/bin/env bash
# Runs `lake comparator` of the project's toolchain: it compares the statements and all definitions
# behind them in Challenge.lean with those of the library, checks the axioms, and has the proofs checked by
# Lean's kernel and by the independent kernels of the toolchain.
# (`--paranoid` selects all of them.)
# In the groups listed under `deep`, lean4lean stops with "deep recursion detected" at its default limit: they
# contain a proof with the number t ^ 30000. There the same kernels are named one by one, and lean4lean gets
# a higher recursion limit and a larger stack. This changes how far it computes, not what it accepts.
# Usage: scripts/verify-comparator.sh [NAME ...]   (default: every directory of SinkhornGradientFlowComparator)
set -euo pipefail
cd "$(dirname "$0")/.."
deep=" Flow2 Initial1 Initial2 Initial5 Initial6 Initial7 Initial8 Initial9 Initial10 Initial11 "
command -v bwrap >/dev/null 2>&1 || { echo "error: bubblewrap (bwrap) is required" >&2; exit 1; }
[ $# -gt 0 ] || set -- $(cd SinkhornGradientFlowComparator && ls -d */ | tr -d /)
[ $# -gt 0 ] || { echo "error: no configuration found" >&2; exit 1; }
config=$(mktemp --suffix=.json); trap 'rm -f "$config"' EXIT
for name in "$@"; do
  echo "== SinkhornGradientFlowComparator/$name"
  file="SinkhornGradientFlowComparator/$name/comparator.json"
  if [[ $deep == *" $name "* ]]; then
    python3 - "$file" "$(lean --print-prefix)/bin" > "$config" <<'PY'
import json, sys
config, bin = json.load(open(sys.argv[1], encoding="utf-8")), sys.argv[2]
config["external_kernels"] = {
    "Lean, paranoid": [f"{bin}/leanchecker-paranoid", "--silent", "--from-export"],
    "lean4lean, recursion limit 100000": ["/usr/bin/env", "LEAN_STACK_SIZE_KB=1048576", f"{bin}/lean4lean", "--config:recDepth=100000", "--import"],
    "nanoda": [f"{bin}/nanoda_bin"],
    "con-leche": [f"{bin}/con-leche"],
    "con-ron": [f"{bin}/con-ron"],
}
json.dump(config, sys.stdout)
PY
    (ulimit -s unlimited 2>/dev/null || true; lake comparator --config "$config")
  else
    lake comparator --config "$file" --paranoid
  fi
done
