#!/usr/bin/env bash
# Replay the closed proof dependencies of the results listed in Audit.lean.
set -euo pipefail
export LEAN_NUM_THREADS=2
cd "$(dirname "$0")"/..
lake build
lake env lean Audit.lean
mapfile -t declarations < <(sed -n 's/^#print axioms //p' Audit.lean)
test "${#declarations[@]}" -gt 0
directory="$(mktemp -d)"
trap 'rm -f "$directory/proofs.ndjson"; rmdir "$directory"' EXIT
lake env leanexport CompleteGraph -- "${declarations[@]}" > "$directory/proofs.ndjson"
lake check --from-export "$directory/proofs.ndjson"
