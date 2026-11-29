#!/usr/bin/env bash
set -eu

# Run through "lake env" from a built checkout of the pinned Mathlib.
source_dir=$(cd "$(dirname "$0")" && pwd)
proof_dir=$(dirname "$source_dir")
structural=false
if [[ ${1:-} == --structure ]]; then structural=true; shift; fi
if [[ $# -gt 1 ]]; then
  echo "usage: replay.sh [--structure] [build-directory]" >&2
  exit 2
fi
base_dir=${1:-$(mktemp -d)}
mkdir -p "$base_dir"
base_dir=$(cd "$base_dir" && pwd)
fingerprint=$(
  {
    lean --version
    sha256sum "$source_dir"/*.lean "$source_dir"/{s4-dag.xz,unpack.py,replay.sh} "$proof_dir"/*.lean | cut -d' ' -f1
  } | sha256sum | cut -d' ' -f1
)
build_dir="$base_dir/$fingerprint"
mkdir -p "$build_dir"
echo "Replay directory $build_dir"
python3 "$source_dir/unpack.py" "$build_dir"
cp "$proof_dir"/*.lean "$source_dir"/*.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"

compile() {
  local module=$1
  if [[ -s $module.olean ]]; then return; fi
  echo "Checking $module"
  lean -j1 -DwarningAsError=true -o "$module.partial.olean" "$module.lean"
  mv "$module.partial.olean" "$module.olean"
}
for module in PalindromeCount PalindromeRigidity AutS4 PalTranslations PalOrbits NormalizeScalar PalGroupTable PalClassSum PalAffineCodes CertMasks PalDag CertLocal CertSound PalNibble PalFastMasks PalFastCheck; do
  compile "$module"
done
while read -r module; do compile "$module"; done < data-modules.txt
for module in Packed PacketWindows PacketFast FinalDecimal; do compile "$module"; done
if $structural; then
  echo "Row soundness, the four endpoint root values and the conditional decimal theorem passed."
  exit 0
fi
while read -r module; do compile "$module"; done < proof-modules.txt
compile PacketAll
