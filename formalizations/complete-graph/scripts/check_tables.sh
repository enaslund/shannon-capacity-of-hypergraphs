#!/usr/bin/env bash
# Rebuild the generated tables in a private copy and compare them byte for byte.
set -euo pipefail
export LEAN_NUM_THREADS=2
cd "$(dirname "$0")"/..
lake build CompleteGraph.PreciseTable
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
cp -R CompleteGraph scripts "$scratch"
mkdir "$scratch/.lake"
ln -s "$PWD/.lake/packages" "$scratch/.lake/packages"
for generator in make_cube make_skew make_explicit make_finite make_ladder make_curve tilt_payments; do
    (cd "$scratch" && python3 -ISB "scripts/$generator.py")
done
diff -qr CompleteGraph "$scratch/CompleteGraph"
lake env lean --run scripts/export_table.lean > "$scratch/bounds.csv"
cmp bounds.csv "$scratch/bounds.csv"
python3 -ISB scripts/check_intervals.py
echo "The generated Lean tables and bounds.csv agree."
