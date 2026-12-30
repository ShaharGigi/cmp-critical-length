#!/usr/bin/env bash
set -euo pipefail
paths=$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(x) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x))')
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$paths"
export LEAN_NUM_THREADS=1
# The standalone copy defines its own Nat notation. Use Mathlib's here.
sed -e 's/^import Std$/import Imports/' -e '/^notation "ℕ"/d' -e '/^-- Only Nat and Bool/d' ../Standalone/RootTable.lean > RootData.lean
sed 's/^import RootTable$/import RootData/' ../Standalone/TightGrid.lean > TightData.lean
for m in RootData TightData Shooting; do
  echo "$m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
