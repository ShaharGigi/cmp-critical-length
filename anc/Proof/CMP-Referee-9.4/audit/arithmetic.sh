#!/usr/bin/env bash
# Rebuild the diagnostic files in a temporary copy and check their hashes.
set -euo pipefail
a=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$a")
orig="$root/CMP-Verification-9"
out="$root/rerun/arithmetic"
mkdir -p "$out"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$orig"
sha256sum -c SHA256SUMS >"$out/manifest-log.txt"
python3 "$a/regenerate.py" "$orig" | tee "$out/regenerate-log.txt"
python3 "$a/distances.py" "$orig" "$out/blocks.csv" | tee "$out/distances-log.txt"
for f in regenerate-log.txt distances-log.txt blocks.csv; do cmp "$out/$f" "$root/evidence/$f"; done
mkdir "$tmp/sharp"
(cd "$tmp" && python3 "$a/makepieces.py")
for f in "$tmp"/sharp/*.lean; do cmp "$f" "$a/sharp/$(basename "$f")"; done
python3 check.py >"$out/checks-log.txt"
cmp checks-log.txt "$out/checks-log.txt"
case $* in
  --quick) echo 'Quick checks passed.'; exit 0 ;;
  "") ;;
  *) echo 'Usage: bash arithmetic.sh [--quick]' >&2; exit 2 ;;
esac
# Copy only the manifested files, even after a local Lake build.
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys,shutil
dest=Path(sys.argv[1])
names=[r.split('  ',1)[1] for r in Path('SHA256SUMS').read_text().splitlines()]
for name in ['SHA256SUMS',*names]:
    file=dest/name
    file.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(name,file)
PY
cd "$tmp"
python3 caps.py | tee "$out/caps-log.txt"
python3 finite/local.py --write | tee "$out/local-log.txt"
python3 finite/certify.py 160 | tee "$out/cert-log.txt"
diff -u <(sed -E 's/; [0-9.]+ s$//; /^identical$/d' finite/replay-log.txt) \
  <(sed -E 's/; [0-9.]+ s$//' "$out/cert-log.txt")
OMP_NUM_THREADS=3 bash independent/run.sh | tee "$out/cpp-log.txt"
python3 independent/coverage.py --write | tee "$out/cov-log.txt"
python3 check.py >"$out/checks-after-log.txt"
cmp checks-log.txt "$out/checks-after-log.txt"
sha256sum -c SHA256SUMS >"$out/after-log.txt"
cmp "$out/manifest-log.txt" "$out/after-log.txt"
echo 'Regenerated files match the original manifest.'
