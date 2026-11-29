#!/bin/sh
# Rebuild every local import and run the audit in a fresh module directory.
set -eu
: "${LEAN_PROJECT:?Set LEAN_PROJECT to a Lake project with the pinned Mathlib dependencies built}"
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$LEAN_PROJECT" && pwd)
objects=$(mktemp -d)
trap 'rm -rf -- "$objects"' EXIT
mathlib_path=$(cd "$project" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$project" && lake env which lean)
export LEAN_PATH="$objects:$mathlib_path"
rebuild() {
  for module in "$@"; do
    echo "Checking $module"
    "$lean_bin" -j1 -M 4700 -DwarningAsError=true -o "$objects/$module.olean" "$module.lean"
  done
}
cd "$sources/../triangle-regular-spectrum"
rebuild TriangleCluster TriangleGraph TriangleCliques SpectrumBlocks
cd "$sources"
rebuild SpectrumComplement SpectrumInducedComplement RowCertificate SmallWitness15 \
  SmallWitness9_17 SmallWitness10_23 SmallOrder CubicTwo MinimumOrders SmallTriangleMinima
"$lean_bin" -j1 -DwarningAsError=true --stdin <<'LEAN'
import SmallTriangleMinima
#print axioms TriangleRegular.Small.three_minimum_orders
#print axioms TriangleRegular.Small.order_9_23
#print axioms TriangleRegular.trianglesAt_eq_cliques
LEAN
