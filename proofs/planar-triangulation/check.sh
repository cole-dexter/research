#!/bin/sh
# Run inside a Lean 4.33.1 Mathlib environment, e.g. lake env sh check.sh.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"

# Compile the shared dependencies before their callers.
set -- Saturation Translation RowPathComplete RowDefect LayerShadow \
  ThreeLayer LayerInduction LayerWalk LayerContradiction CyclicList CyclicProfile \
  FourArithmetic FourTransfer ToricArithmetic LayerBudget FloorTransfer \
  BoundaryLayerEnvelope BoundarySummandTransfer BoundedDeficit CollinearInteriorTransfer \
  CommonRayTriangles DefectSuperadditivity EhrhartCorrection FourCompanionRows \
  HexagonTransform HomotheticHoleCharge IsolatedDefectsAndSingleArch MixedHoleRow \
  ProjectionWidth RankThreePair SaturatedResidues SharedDifferenceCut SingleDefectPath \
  SixSiteBudget SparseTransfer TwoInteriorTransfer TwoRowTerminal TwoTurnSingleArch \
  UniformAreaCutoff

printf 'import Lean\n' > "$work/audit.lean"
for name do
  printf 'Checking %s\n' "$name"
  lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
  printf 'import %s\n' "$name" >> "$work/audit.lean"
done

cat >> "$work/audit.lean" <<'LEAN'
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for imp in env.header.imports do
    if imp.module == `Init || imp.module == `Lean then continue
    let some idx := env.getModuleIdx? imp.module | throwError "missing module {imp.module}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      if !decl.isTheorem then continue
      count := count + 1
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do
          throwError "{decl.name} uses unexpected axiom {ax}"
  logInfo m!"Verified axiom dependencies of {count} theorems (including generated theorems)."
LEAN
lean -DwarningAsError=true --stdin < "$work/audit.lean"
