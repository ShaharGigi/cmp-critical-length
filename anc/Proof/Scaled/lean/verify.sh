#!/bin/bash
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
base=$(realpath "${1:?path to built CMP-Referee-9.4}")
dest=$(mktemp -d)
trap 'rm -rf "$dest"' EXIT
cp "$project/lean/"{*.lean,deps.txt} "$dest/"
cd "$dest"
export LEAN_PATH="$dest:$base/rerun/hl:$base/rerun/osc:$base/audit:$base/CMP-Verification-9/lean:$LEAN_PATH" LEAN_NUM_THREADS=1
lean -DwarningAsError=true -o Scaled.olean Scaled.lean >lean-log.txt || { cat lean-log.txt; exit 1; }
lean -DwarningAsError=true --run ReplayScaled.lean deps.txt Scaled.olean >kernel-log.txt
for x in lean kernel; do diff -u "$project/tests/$x-log.txt" "$x-log.txt"; cat "$x-log.txt"; done
