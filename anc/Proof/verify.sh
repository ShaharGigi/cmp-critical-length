#!/usr/bin/env bash
# Run this wrapper from an unpacked copy. It never edits the embedded projects.
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
mode=${1:-check}
case "$mode" in
  check|quick|spec|full) ;;
  *) echo 'Use bash verify.sh [check|quick|spec|full]' >&2; exit 2;;
esac
if [[ $# -gt 1 ]];then echo 'Supply at most one mode.' >&2; exit 2; fi
if [[ "$mode" == spec ]]; then
  # Capture the caller's LEAN_PATH before any directory change.
  exec python3 -B "$base/lake-absolute.py" bash "$base/check-statement.sh"
fi
cd "$base"
export PYTHONDONTWRITEBYTECODE=1
sha256sum --quiet -c SHA256SUMS
echo 'Outer inventory agrees.'
(cd CMP-Referee-9.4 && python3 -B audit/evidence.py)
if [[ "$mode" == check ]]; then exit 0; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R CMP-Referee-9.4 "$tmp/project"
d="$tmp/project"
cd "$d"
bash audit/arithmetic.sh --quick
python3 -B audit/priority.py
if [[ "$mode" == quick ]]; then
  echo 'Quick arithmetic checks passed. No Lean proof was replayed in this mode.'
  exit 0
fi
cd CMP-Verification-9/lean
# Full mode needs a working elan/Lake installation and network access for dependencies.
lake update
lake exe cache get
lake build Mathlib.RingTheory.Algebraic.Integral Mathlib.Tactic.FinCases
mapfile -t imports < <(grep '^Mathlib[.]' ../../audit/hl/deps.txt)
lake build "${imports[@]}"
lake build Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
lake env python3 -B "$base/lake-absolute.py" bash ../../audit/verify.sh
lake env python3 -B "$base/lake-absolute.py" bash "$base/Scaled/lean/verify.sh" "$d"
echo 'Paper A core, audits, Hankel, Hermite-Lindemann and scaling checks passed.'
