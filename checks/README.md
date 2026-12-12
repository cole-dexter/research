# Verification programs

Run [the catalog check](catalog.py) with `python3 -I checks/catalog.py` from the repository root to compare the manuscript counts, paired editions and local Markdown paths. It skips third-party source snapshots. The mathematical checks below are separate.

These programs check particular claims in the [papers](../papers/README.md) and [technical notes](../notes/README.md). The linked guides give the hypotheses, finite ranges and dependencies for each check.

## Two short examples

From the repository root, run either command with Python 3.10 or later. Both use only the standard library.

```sh
python3 -I checks/oeis-a378980/verify.py
python3 -I checks/ame-six-support.py
```

- The [prime-shift verifier](oeis-a378980/verify.py) independently factors the proposed [A378980 counterexample](../papers/oeis-a378980.md). A quotient of **1,029** verifies the divisibility condition. A greatest common divisor of **37** disproves the coprimality claim.
- The [entanglement verifier](ame-six-support.py) checks the finite cases used in the [support lower bound](../notes/ame-six-support.md). The final counts **201** and **15** account for all 216 residual ternary cases. The exact minimum remains open.

## Checks by subject

| Subject | Programs | What the check covers |
| --- | --- | --- |
| Planar geometry | [Triangulation inequality](planar-triangulation-inequality/) | [Finite integer comparisons in the proof](../papers/planar-triangulation-inequality.md#reproduce-the-checks) |
| Convex geometry | [Mixed subdivisions](mixed-subdivisions/) | [Twelve finite and symbolic checks for Papers I–IV](../papers/mixed-subdivisions.md) |
| Phylogenetic trees | [Ordered leaf attachment](ola-tree-encodings/check_ola_bounds.cpp) | [Finite move bounds and examples](../papers/ola-tree-encodings.md#verification-and-reproduction) |
| Quantum information | [Bell probabilities](qutrit-bell-schmidt-number/check.py) · [Rényi thresholds](renyi-subadditivity-rank-thresholds/check_thresholds.py) | [Line tests and examples](../papers/qutrit-bell-schmidt-number.md#reproduction-and-scope) · [Rank thresholds](../papers/renyi-subadditivity-rank-thresholds.md) |
| Graph theory | [Graph atlas](extremal-graph-localization/graph_atlas_check.py) | [Metric dimensions through seven vertices and additional ear tests](extremal-graph-localization/graph_atlas_check.md) |
| Scheduling | [Scenario scheduling](minmax-scenario-completion/verify.py) · [Social golfer](almost-uniform-social-golfer/) | [Load vectors and thresholds](../papers/minmax-scenario-completion.md#verification) · [Group designs](../papers/almost-uniform-social-golfer.md) |
| Words | [Fixed gap](fixed-hamming-levenshtein-levels/run_covers.py) · [Three runs](three-run-edit-gap/check_gap.cpp) | [Run and position counts](../papers/fixed-hamming-levenshtein-levels.md#verification) · [Edit distances](../papers/three-run-hamming-levenshtein.md) |

For earlier investigations see the [planar archive](../notes/planar-triangulation/README.md) and [four-copy Werner note](../notes/four-copy-werner.md). Further [enumerations and searches](../computations/README.md), [Lean proofs](../proofs/README.md) and [recurrence certificates](../certificates/README.md) have separate guides.
