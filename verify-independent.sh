#!/usr/bin/env bash
# Run in an environment with Mathlib 4.19.0 and the pinned Lean4Lean executable.
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
checker=$(realpath "$(command -v "${LEAN4LEAN:-lean4lean}")")
lean --version | grep -F 'version 4.19.0,'
ext=$(python3 -c 'import os;print(":".join(os.path.realpath(p) for p in os.environ["LEAN_PATH"].split(":") if p))')
cd "$here"
(cd anc && sha256sum --quiet -c SHA256SUMS)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
root=anc/Proof/CMP-Referee-9.4
cp Challenge.lean Solution.lean "$tmp/"
while read -r obj; do cp "$root/${obj%.olean}.lean" "$tmp/"; done <"$root/audit/replay-order.txt"
mapfile -t mods < <(sed -e 's|.*/||' -e 's/\.olean$//' "$root/audit/replay-order.txt")
[[ ${#mods[@]} -eq 142 ]]
extra=()
if [[ $# == 1 && ${1:-} == --semantic ]]; then
  extra=(PublishedCMP BasisAudit CheckPublished)
  for name in "${extra[@]}"; do cp "verification/semantic/$name.lean" "$tmp/"; done
elif [[ $# != 0 ]]; then
  echo 'Usage: verify-independent.sh [--semantic]' >&2
  exit 2
fi
cd "$tmp"
export LEAN_PATH="$tmp:$ext"
for name in Challenge "${mods[@]}" Solution "${extra[@]}"; do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.out" || { cat "$name.out"; exit 1; }
  "$checker" -v "$name" > "$name.replay" 2>&1 || { tail -40 "$name.replay"; exit 1; }
  grep -Fx "replaying $name" "$name.replay"
  if grep -q '^adding axiomDecl ' "$name.replay"; then echo "Unexpected axiom in $name"; exit 1; fi
done
grep -F 'adding thmDecl CMPChallenge.solution' Solution.replay
cat Solution.out
python3 - <<'PY'
import re
s=open('Solution.out').read()
m=re.search(r"'CMPChallenge.solution' depends on axioms: \[([^\]]+)\]",s)
if not m or set(m[1].split(', '))!={'propext','Classical.choice','Quot.sound'}:raise SystemExit('Unexpected axioms')
PY
if (( ${#extra[@]} )); then
  grep -Fx 'adding thmDecl PublishedCMP.independentForm' CheckPublished.replay
  cat CheckPublished.out
  diff -u "$here/verification/semantic/logs/axioms.txt" CheckPublished.out
  echo 'All four semantic axiom reports match.'
fi
echo 'Lean4Lean module replay and target axiom check passed.'
# Negative control in a disposable copy. The original challenge remains unchanged.
mkdir negative
cp Solution.lean negative/
sed 's/IsLeast {x : ℝ | 0 < x ∧ HasSum (term m x) 0} (length m)/IsLeast {x : ℝ | 0 < x ∧ HasSum (term m x) 0} (length m + 1)/' Challenge.lean > negative/Challenge.lean
cd negative
export LEAN_PATH="$PWD:$LEAN_PATH"
grep -q 'length m + 1' Challenge.lean
lean -DwarningAsError=true -o Challenge.olean Challenge.lean
if lean -DwarningAsError=true Solution.lean > failure.log 2>&1; then
  echo 'Negative control was unexpectedly accepted' >&2
  exit 1
fi
grep -i 'type mismatch' failure.log
grep -F 'length m + 1' failure.log
echo 'Shifted-root control rejected as expected.'
