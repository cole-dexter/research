#!/bin/sh
# Lean 4.33.1 with matching Mathlib in the environment.
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp"/
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for module in ScheduleMoments DesignIncidence SixFactorizations; do
    lean -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done
