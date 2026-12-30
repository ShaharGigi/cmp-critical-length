#!/usr/bin/env bash
# Requires the earlier OscResults build and the pinned Mathlib dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out="$root/rerun/hl"
mkdir -p "$out"
cd "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$root/rerun/osc:$root/audit:$root/CMP-Verification-9/lean:$LEAN_PATH"
L=(lean -DwarningAsError=true)
files=()
while read -r name; do
  echo "Checking $name.lean"
  cp "$here/$name.lean" .
  "${L[@]}" -o "$name.olean" "$name.lean"
  files+=("$name.olean")
done < "$here/order.txt"
"${L[@]}" "$here/InspectHL.lean" >hl-log.txt
"${L[@]}" --run "$here/ReplayHL.lean" "$here/deps.txt" "${files[@]}" >hl-kernel-log.txt
for log in hl-log.txt hl-kernel-log.txt; do diff -u "$root/evidence/$log" "$log"; done
echo 'Hermite-Lindemann and unconditional endpoint checks completed.'
