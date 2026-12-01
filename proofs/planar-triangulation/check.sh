#!/bin/sh
# Run inside a Lean 4.33.1 Mathlib environment (for example, lake env sh check.sh).
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for name in Saturation RowPathComplete RowDefect Translation LayerShadow ThreeLayer LayerInduction LayerWalk LayerContradiction CyclicList CyclicProfile FourArithmetic FourTransfer ToricArithmetic; do
  lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done
