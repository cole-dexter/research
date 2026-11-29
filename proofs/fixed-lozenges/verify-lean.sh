#!/bin/sh
# Rebuild the board-count proof from source and print the final theorem's axioms.
set -eu
: "${LEAN_PROJECT:?Set LEAN_PROJECT to a Lake project with the pinned Mathlib and dependencies built}"
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$LEAN_PROJECT" && pwd)
olean_dir=$(mktemp -d)
trap 'rm -rf -- "$olean_dir"' EXIT
mathlib_path=$(cd "$project" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$project" && lake env which lean)
cd "$sources"
export LEAN_PATH="$olean_dir:$mathlib_path"
for suffix in Count Geometry Arms Samples Interpolation Newton Coordinates Matching \
              Series PartitionNewton Board Tilings BoardSum BoardSeries Reciprocal RatioSeries \
              BoardCoeff Local Threshold ClippedTable ClippedSum Main EvenFinite; do
  module="Lozenge$suffix"
  echo "Checking $module"
  "$lean_bin" -j1 -M 4700 -DwarningAsError=true -o "$olean_dir/$module.olean" "$module.lean"
done
"$lean_bin" -j1 -DwarningAsError=true --stdin <<'LEAN'
import LozengeMain
import LozengeEvenFinite
#check Lozenge.mathar_tilings
#print axioms Lozenge.mathar_tilings
#print axioms Lozenge.mathar_five_six
#print axioms LozengeEvenFinite.digit_capacity
#print axioms LozengeEvenFinite.small_discrepancies
#print axioms LozengeEvenFinite.large_dominance
LEAN
