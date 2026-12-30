#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lean --version
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lean -DwarningAsError=true -c "$d/TwoStep.c" TwoStep.lean
leanc -O3 -o "$d/check" "$d/TwoStep.c"
"$d/check"
