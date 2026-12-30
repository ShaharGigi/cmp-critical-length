#!/usr/bin/env bash
# The parent build supplies Endpoints.olean. Use the pinned Lake environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out="$root/rerun/osc"
mkdir -p "$out"
cd "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$root/audit:$root/CMP-Verification-9/lean:$LEAN_PATH"
L=(lean -DwarningAsError=true)
files=()
while read -r name; do
  echo "Checking $name.lean"
  cp "$here/$name.lean" .
  "${L[@]}" -o "$name.olean" "$name.lean"
  files+=("$name.olean")
done < "$here/order.txt"
"${L[@]}" "$here/OscInspect.lean" >osc-log.txt
"${L[@]}" --run "$here/Replay.lean" "$here/deps.txt" "${files[@]}" >osc-kernel-log.txt
for log in osc-log.txt osc-kernel-log.txt; do diff -u "$root/evidence/$log" "$log"; done
echo 'Hankel and endpoint checks completed.'
