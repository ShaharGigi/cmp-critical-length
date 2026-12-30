#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
cd "$base"
sha256sum --quiet -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp CMP-Referee-9.4/audit/Textbook.lean "$tmp/"
cd "$tmp"
lean --version |grep -F 'version 4.19.0,'
lean -DwarningAsError=true -o Textbook.olean ./Textbook.lean
cat >Display.lean <<'LEAN'
import Textbook
#print Textbook.space
#print Textbook.zeroBound
#print Textbook.interpolation
#print Textbook.term
#print Textbook.length
#print Textbook.claim
LEAN
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -DwarningAsError=true ./Display.lean
echo 'The independent definitions compile. This mode does not check the proof.'
