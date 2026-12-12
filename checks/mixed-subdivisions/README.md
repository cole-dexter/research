# Exact checks for mixed subdivisions

These programs test finite examples and polynomial identities for Papers I–IV. The geometric constructions and the arguments for arbitrary inputs are in the manuscripts. [Lean certificates](../../proofs/mixed-subdivisions/) cover selected deductions.

## Replay

Use Python 3.10 or later. Only the terminal comparison needs SymPy. From the research repository root on Linux or macOS, run the following commands.

~~~sh
check_env=$(mktemp -d)
python3 -m venv "$check_env"
"$check_env/bin/python" -m pip install sympy==1.14.0
"$check_env/bin/python" -I checks/mixed-subdivisions/run.py
~~~

[The runner](run.py) starts a separate interpreter with assertions enabled for each program. It stops at the first failure. The expected final line is `All 12 checks passed.` To replay a single example, replace `run.py` with its filename. Keep the files together because the record and polygon checks reuse the exact intersection routines.

| Paper | Checks | Coverage |
| --- | --- | --- |
| I | [Terminal comparison](terminal-check.py), [staircase](staircase.py) | Fifteen symbolic identities conditional on the row estimates. At $m=10$, a positive combination of strict inequalities rules out 40 changes for the prescribed staircase. |
| II | [Seven sites](seven-points.py), [nine sites](table-nine.py), [records](check_triangle_records.py) | Exact mixed counts and lifting witnesses. The record calculation tests 64 triples of block sizes and all pairwise face intersections on five selected triples. |
| III | [Two paths](two-paths.py), [oriented cells](verify_oriented_cells.py), [real branches](root-branches.py) | Pairwise feasibility and a three-cell obstruction, 2,048 subfamilies on a square, four perturbed polygons and a supplementary example with three leading slopes. |
| IV | [Coefficient boxes](even_obstruction.py), [projective examples](projective_examples.py), [boundary comparison](four-dimensional.py), [flag examples](flag-examples.py) | Small rational and quadratic-field boxes, exact parameter bounds in dimensions 6, 8 and 10, plus seven sample lower hulls in dimension four. The large examples use integer inequalities without enumerating their sites. |

In the branch example, the two minimum terms of each polynomial have opposite signs at each listed slope. The program checks the nonzero determinants and the even exponents. The implicit function theorem then gives a simple positive branch for each slope. Changing the signs of the two coordinates independently gives four real branches per slope.

The boundary example tests the proposed lower bound of four fifths of the boundary tetrahedron count for cells of type $(3,1)$. Its volume comparison gives an upper bound of three cells where that proposal would require eight. This rules out that particular estimate. The general four-dimensional inequality remains open.

The manuscripts describe contributions by Cole Dexter, Gemini 4 Carbon, GPT 6.2 Astra and OpenAI Codex agents.
