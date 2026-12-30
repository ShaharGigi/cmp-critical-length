#!/usr/bin/env bash
set -euo pipefail
paths=$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(x) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x))')
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$paths"
export LEAN_NUM_THREADS=1
lean --version
for m in Imports Inertia Interpolate FiniteCS RatioChecks Power; do
  echo "$m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
