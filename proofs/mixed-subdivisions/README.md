# Lean certificates for mixed subdivisions

The eight modules check 100 public theorems supporting Papers I–IV. They cover selected arguments and calculations. The construction of subdivisions, the count of projected simplices and the geometric estimates feeding these calculations remain written proofs.

| Paper | Modules | What Lean checks |
| --- | --- | --- |
| I | [Schedules](FuelSchedulesAndEndpoint.lean), [terminal comparison](HollowTerminalInterpolation.lean), [applications](StabilityAndApplications.lean) | 53 results on rounding, the terminal comparison given the row bounds, stability, sign counts and conservation identities. |
| II | [Records](SharpTriangleRecords.lean), [products](SequelRegularityAndProducts.lean) | 16 results including a two-list merge under the geometric separation hypothesis, count comparisons and product formulas. |
| III | [Simultaneous lifting](CoherentOptimizationAndApplications.lean) | 13 results including the cyclic contradiction, the polygon potential under the stated inequalities and Euler arithmetic. |
| IV | [Join estimates](JoinObstructions.lean), [auxiliary calculations](EvenDimensionalSkeletonAndJoins.lean) | 18 results on exponent gaps, projected counts, matrices and weighted inequalities given bounds on the cell counts. |

## Replay

Use Lean **4.33.1**, Python 3.10 or later and a built [Mathlib checkout at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With elan and Lake installed, start in the research repository root. The first three setup commands use a fresh checkout in a temporary directory. Skip them if you already have a built checkout at that commit and set `MATHLIB_WORKSPACE` to its absolute path.

~~~sh
MATHLIB_WORKSPACE=$(mktemp -d)
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB_WORKSPACE"
git -C "$MATHLIB_WORKSPACE" checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
runner="$PWD/proofs/mixed-subdivisions/check.py"
(cd "$MATHLIB_WORKSPACE" && lake exe cache get && lake env python3 -I "$runner")
~~~

[The runner](check.py) checks every module with warnings treated as errors and reads each public theorem’s `#print axioms` report. It fails on an absent report or a dependency outside `propext`, `Classical.choice` and `Quot.sound`. The expected final count is 100. A private helper lemma for the merge is checked during compilation and excluded from this count.

[Finite examples and symbolic checks](../../checks/mixed-subdivisions/) use a separate Python runner. The manuscripts describe contributions by Cole Dexter, Gemini 4 Carbon, GPT 6.2 Astra and OpenAI Codex agents.
