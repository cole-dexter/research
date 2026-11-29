#!/bin/sh
# Compile each local module from source against the pinned Mathlib project.
set -eu
: "${LEAN_PROJECT:?Set LEAN_PROJECT to a built project with the pinned Mathlib revision}"
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$LEAN_PROJECT" && pwd)
objects=$(mktemp -d)
trap 'rm -rf -- "$objects"' EXIT
mathlib_path=$(cd "$project" && lake env printenv LEAN_PATH)
lean_bin=$(cd "$project" && lake env which lean)
export LEAN_PATH="$objects:$mathlib_path"
cd "$sources"
while IFS= read -r path; do
  case $path in
    */*) dir=${path%/*}; module=${path##*/} ;;
    *) dir=.; module=$path ;;
  esac
  echo "Checking $module"
  (cd "$dir" && "$lean_bin" -j1 -M 5200 -DwarningAsError=true -o "$objects/$module.olean" "$module.lean")
done <<'MODULES'
TriangleCluster
TriangleGraph
SpectrumArithmetic
SpectrumBlocks
SpectrumClassData
SpectrumRows
SpectrumGap
TriangleSpectrum
SpectrumInterlace
TriangleCliques
SpectrumCenters
EquipartiteRecognition
SpectrumRecognition
SpectrumTuran
SpectrumSharpBands
SpectrumWitness
SpectrumProduct
SpectrumTuranRook
SpectrumShell
../small-triangle-regular-graphs/SpectrumComplement
../small-triangle-regular-graphs/SpectrumInducedComplement
SharpRowOverlap
NearCliqueRows
NearCliquePartition
FirstOffsetDouble
FirstOffsetCocktail
FirstOffsetExistence
FirstOffsetConstructions
SpectrumFirstOffset
MatchingReduction
SecondaryGap
SpectrumRecursive
../small-triangle-regular-graphs/RowCertificate
SparseCopies
../small-triangle-regular-graphs/SmallOrder
SparseOrders
AbelianRigidity
CayleyCluster
OffsetComplement
OffsetGraphOrder
Nine
Eighteen
AbelianOffset
InfiniteOffsets
GroupTriples
SixPrime
GroupOffset
ResiduePrimes
NoCayleyFamily
GroupPositiveOffset
AffineThrees
TwoThrees
SixPrimePositive
GroupOffsetCriterion
TriangleIncidence
ThirdBandNecessity
ThirdBandCycle
ThirdBandTriangles
ThirdBand
MODULES
"$lean_bin" -j1 -M 5200 -DwarningAsError=true --stdin <<'LEAN'
import SpectrumInterlace
import TriangleCliques
import SpectrumTuran
import SpectrumSharpBands
import SpectrumWitness
import SpectrumProduct
import SpectrumTuranRook
import SpectrumFirstOffset
import SpectrumRecursive
import NoCayleyFamily
import GroupOffsetCriterion
import ThirdBand
#print axioms TriangleRegular.turan_rook_collision
#print axioms TriangleRegular.twinComplement_parameters
#print axioms TriangleRegular.balanced_turan_parameters
#print axioms TriangleRegular.sharp_graph_bands
#print axioms TriangleRegular.connected_recognition_iff
#print axioms TriangleRegular.trianglesAt_eq_cliques
#print axioms TriangleRegular.one_sided_graph_bands
#print axioms TriangleRegular.unrestricted_gap
#print axioms TriangleRegular.interlaced_forbidden
#print axioms TriangleRegular.center_components_exact
#print axioms TriangleRegular.first_offset_iff
#print axioms TriangleRegular.second_offset_gap
#print axioms TriangleRegular.offset_sixteen_graph_iff
#print axioms TriangleRegular.offset_sixteen_abelian_iff
#print axioms TriangleRegular.unbounded_no_cayley
#print axioms TriangleRegular.offset_sixteen_group_iff_prime
#print axioms TriangleRegular.third_band_iff
LEAN
