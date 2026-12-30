#!/usr/bin/env bash
# Called in the pinned Lake environment, after verify.sh creates all objects.
set -euo pipefail
a=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$a")
cd "$root"
# The integrity check also ties the order and external imports to the sources.
python3 "$a/evidence.py" >&2
mapfile -t objects < "$a/replay-order.txt"
test "${#objects[@]}" -eq 142
case "$*" in
  --plan) printf '%s\n' "${objects[@]}"; exit 0 ;;
  ""|--command|--check) ;;
  *) echo 'Usage: bash audit/replay.sh [--plan|--command|--check]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=1
cmd=(lean -DwarningAsError=true --run audit/KernelAudit.lean audit/deps.txt "${objects[@]}")
if [ "$*" = --command ]; then
  printf 'LEAN_NUM_THREADS=1'
  printf ' %q' "${cmd[@]}"
  printf '\n'
  exit 0
fi
for file in "${objects[@]}"; do
  test -s "$file" || { echo "Missing $file. Run the full build first." >&2; exit 1; }
done
if [ "$*" = --check ]; then echo 'All 142 compiled files are present.'; exit 0; fi
mkdir -p rerun
"${cmd[@]}" | tee rerun/kernel-log.txt
diff -u evidence/kernel-log.txt rerun/kernel-log.txt
