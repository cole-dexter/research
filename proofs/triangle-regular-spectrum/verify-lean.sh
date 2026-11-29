#!/bin/sh
# Rebuild the triangle-regular graph proofs in a fresh directory.
set -eu
: "${LEAN_PROJECT:?Set LEAN_PROJECT to a Lake project with the pinned Mathlib and dependencies built}"
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$LEAN_PROJECT" && pwd)
objects=$(mktemp -d)
trap 'rm -rf -- "$objects"' EXIT
mathlib_path=$(cd "$project" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$project" && lake env which lean)
cd "$sources"
export LEAN_PATH="$objects:$mathlib_path"
for module in TriangleCluster TriangleGraph SpectrumArithmetic SpectrumBlocks SpectrumClassData \
              SpectrumRows SpectrumGap TriangleSpectrum SpectrumInterlace TriangleCliques \
              SpectrumProduct EquipartiteRecognition SpectrumCenters SpectrumRecognition SpectrumSharpBands SpectrumTuran \
              SpectrumWitness SpectrumTuranRook; do
  echo "Checking $module"
  "$lean_bin" -j1 -M 4700 -DwarningAsError=true -o "$objects/$module.olean" "$module.lean"
done
"$lean_bin" -j1 -DwarningAsError=true --stdin <<'LEAN'
import SpectrumInterlace
import TriangleCliques
import SpectrumTuran
import SpectrumSharpBands
import SpectrumWitness
import SpectrumProduct
import SpectrumTuranRook
#print axioms TriangleRegular.turan_rook_collision
#print axioms TriangleRegular.twinComplement_parameters
#print axioms TriangleRegular.balanced_turan_parameters
#print axioms TriangleRegular.sharp_graph_bands
#print axioms TriangleRegular.connected_recognition_iff
#print axioms TriangleRegular.trianglesAt_eq_cliques
#print axioms TriangleRegular.one_sided_graph_bands
#print axioms TriangleRegular.center_connected_turan
#print axioms TriangleRegular.center_component_recognition
#print axioms TriangleRegular.Product.product_realizes
#print axioms TriangleRegular.unrestricted_graph_bands
#print axioms TriangleRegular.unrestricted_gap
#print axioms TriangleRegular.interlaced_forbidden
#print axioms TriangleRegular.center_components_exact
LEAN
