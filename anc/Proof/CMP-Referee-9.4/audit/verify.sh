#!/usr/bin/env bash
# Run in the pinned Lake environment. See the top-level README.
set -euo pipefail
a=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$a")
orig="$root/CMP-Verification-9"
d="$orig/lean"
out="$root/rerun"
mkdir -p "$out"
(cd "$orig" && sha256sum -c SHA256SUMS >"$out/manifest-log.txt")
export LEAN_NUM_THREADS=1
python3 "$a/evidence.py"
case $* in
  "")
    if compgen -G "$d/*.olean" >/dev/null || compgen -G "$a/*.olean" >/dev/null ||
        compgen -G "$a/sharp/*.olean" >/dev/null; then
      echo 'Use a fresh extraction to rebuild, or --inspect for already compiled modules.' >&2
      exit 2
    fi
    (cd "$d" && bash verify.sh 2>&1 | tee "$out/fresh-log.txt")
    (cd "$orig" && python3 check.py "$out/fresh-log.txt" | tee "$out/quick-log.txt")
    # The first line of the log includes platform information.
    diff -u <(tail -n +2 "$d/verification-log.txt") <(tail -n +2 "$out/fresh-log.txt")
    ;;
  --inspect) ;;
  *) echo 'Usage: bash verify.sh [--inspect]' >&2; exit 2 ;;
esac
export LEAN_PATH="$d:$a:$a/sharp:$LEAN_PATH"
L=(lean -DwarningAsError=true)
cd "$d"
"${L[@]}" ../finite/Reject.lean
"${L[@]}" ../inspect/Statements.lean >"$out/expanded-log.txt"
diff -u ../inspect/Statements-log.txt "$out/expanded-log.txt"
cd "$a"
if [ "$#" = 0 ]; then
  for f in Textbook GramBridge Correspondence Endpoints; do
    echo "Checking $f.lean"
    "${L[@]}" -o "$f.olean" "$f.lean"
  done
  (cd sharp
    for f in SharpTest Limit{1..17} LimitDone Attainment; do
      echo "Checking $f.lean"
      "${L[@]}" -o "$f.olean" "$f.lean"
    done)
fi
"${L[@]}" Wronskian.lean >"$out/wronskian-log.txt"
"${L[@]}" Surface.lean >"$out/surface-log.txt"
diff -u "$root/evidence/surface-log.txt" "$out/surface-log.txt"
diff -u "$root/evidence/wronskian-log.txt" "$out/wronskian-log.txt"
if [ "$#" = 0 ]; then
  bash "$a/replay.sh"
  bash "$a/osc/verify.sh"
  bash "$a/hl/verify.sh"
fi
echo 'Lean checks completed.'
