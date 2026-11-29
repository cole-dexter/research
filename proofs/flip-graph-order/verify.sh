#!/usr/bin/env bash
# Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
# Run under "lake env" in the Mathlib project identified in the verification note.
set -euo pipefail
module_dir=$(cd "$(dirname "$0")" && pwd)
artifact_dir=$(mktemp -d)
trap 'rm -rf "$artifact_dir"' EXIT
export LEAN_PATH="$artifact_dir:${LEAN_PATH:-}"
check() {
    local directory=$1 module=$2
    echo "Checking $module"
    lean -j1 -DwarningAsError=true --root="$directory" -o "$artifact_dir/$module.olean" "$directory/$module.lean"
}
modules=(FlipCore FlipConvention FlipDefect FlipSlack FlipComponents FlipEquality FlipConverse
         FlipPacking FlipConstruction FlipMinimum FlipOverlap FlipSmallLower FlipFourteen FlipRedLayer FlipBlue
         FlipDensity FlipTwoSide FlipParameters)
for module in "${modules[@]}"; do check "$module_dir" "$module"; done
check "$(dirname "$module_dir")" FlipGraphOrder
check "$module_dir" FlipGrowth
