#!/usr/bin/env bash
set -euo pipefail
audit=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "${1:?Pass the original extracted repository directory}")
(cd "$audit" && sha256sum --quiet -c SHA256SUMS)
for f in Challenge Solution; do cmp "$audit/$f.lean" "$repo/$f.lean"; done
exec bash "$repo/verify-independent.sh" --semantic
