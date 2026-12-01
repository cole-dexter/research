#!/bin/sh
# Run under Lean 4.33.1 with matching Mathlib on LEAN_PATH.
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp"/
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for module in Alignment EditPaths EditMetric ThreeRuns Witness Counterexample FourRuns; do
    lean -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done
