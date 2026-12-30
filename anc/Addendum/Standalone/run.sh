#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
export LEAN_NUM_THREADS=1
lean --version
check_one() {
  lean -DwarningAsError=true -o "$1.olean" "$1.lean"
  echo "$1 verified"
}
export -f check_one
check_one RootTable
check_one CountTable
check_one GapGrid
check_one IntervalTest
printf '%s\n' Caps TablePiece{0..17} | xargs -n 1 -P "${JOBS:-3}" bash -c 'set -e; check_one "$1"' _
check_one TableDone
check_one FiniteAudit
