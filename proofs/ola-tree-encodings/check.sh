#!/bin/sh
# Kernel-verify all Lean 4.36.0 proofs for Ordered Leaf Attachment (OLA) tree encodings
# with warnings treated as errors and an automated axiom audit (zero sorry, zero native_decide).
set -eu
if command -v lean >/dev/null 2>&1; then
    LEAN_BIN="lean"
elif [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
else
    echo "Error: lean executable not found on PATH or in \$HOME/.elan/bin/lean" >&2
    exit 1
fi

src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp"/
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"

for module in Basic NegativeEntries SingleSPR AgreementBound; do
    "$LEAN_BIN" -R "$tmp" -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done

cat > "$tmp/AxiomAudit.lean" <<'EOF'
import Basic
import NegativeEntries
import SingleSPR
import AgreementBound

#print axioms OLA.filter_le_annotate_eq
#print axioms OLA.olaEncode_eq_olaVector
#print axioms OLA.olaEntry_subtree_locality
#print axioms OLA.olaEntry_neg_iff_same_child
#print axioms OLA.ordered_pair_split_identity
#print axioms OLA.muNeg_add_phiPos_eq
#print axioms OLA.muNeg_le_caterpillar
#print axioms OLA.yule_expectation_recurrence
#print axioms OLA.slope_diff_ident
#print axioms OLA.lower_envelope_step_hi
#print axioms OLA.lower_envelope_step_lo
#print axioms OLA.olaDist_single_rSPR_le
#print axioms OLA.conjecture_5_weighted_expectation
#print axioms OLA.sharpT2_attains_bound
#print axioms OLA.sharpT3_attains_bound
#print axioms OLA.forest_excess_identity
#print axioms OLA.open_problem_2_universal_bound
#print axioms OLA.open_problem_2_linear_constant
#print axioms OLA.common_clade_mismatch_iff
#print axioms OLA.witnessWA_two_step_rSPR
#print axioms OLA.minimal_six_leaf_witness
EOF

audit_out=$("$LEAN_BIN" -R "$tmp" -DwarningAsError=true "$tmp/AxiomAudit.lean")
echo "$audit_out"

if echo "$audit_out" | grep -qE 'sorryAx|ofReduceBool'; then
    echo "Error: forbidden axiom (sorryAx or Lean.ofReduceBool) detected!" >&2
    exit 1
fi

bad_lines=$(echo "$audit_out" | grep -vE "^'.*' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" || true)
if [ -n "$bad_lines" ]; then
    echo "Error: unexpected axiom output:" >&2
    echo "$bad_lines" >&2
    exit 1
fi

echo "All 4 Lean modules compiled cleanly (-DwarningAsError=true) and passed the standard-axioms audit."
