# Lean proofs

[Left to Solve archive](../left-to-solve/) · Browse submissions, source versions, manuscripts and verification records by problem.

[December 2026 formal contributions](december-2026.md) · Five MathOverflow formalizations and three Ramsey case reductions, with source links and review records.

The [research index](../research-index.md) describes the questions and results. Use the project guides below to find the exact Lean statements, prerequisites and commands. The scope of each formalization varies.

| Project | What Lean checks | Where to start |
| --- | --- | --- |
| Planar triangulation inequality | Ten scalar lemmas used in the written geometric proof | [Instructions](../papers/planar-triangulation-inequality.md#reproduce-the-checks) · [Two Lean files](planar-triangulation-inequality/) |
| Mixed subdivisions | 100 selected deductions in eight modules across four papers | [Lean replay](mixed-subdivisions/) · [Scope](../papers/mixed-subdivisions.md) |
| Ordered leaf attachment in phylogenetic trees | The single-move height bound, expectation formulas, agreement-forest estimates and a six-leaf witness | [Module guide and replay](ola-tree-encodings/README.md) |
| Bell-diagonal qutrit pairs | Both directions of the centered Bell-line criterion | [Formal statement and replay](qutrit-bell-schmidt-number/README.md) |
| Rényi entropy | Probability and matrix lemmas used to prove the rank thresholds | [Lean build order](renyi-subadditivity-rank-thresholds/README.md) · [Mathematical scope](../papers/renyi-subadditivity-rank-thresholds.md) |
| Hamming–Levenshtein gap | Alignment, the three-run formula and a counterexample | [Theorem guide](three-run-edit-gap/README.md) |
| Palindromic Hamiltonian words | Exact word and orbit counts for the symmetric group on four letters | [Certificate replay](palindromic-hamiltonian/certificate/README.md) |
| Bounded displacement | The order-1,780 recurrence and its minimality at width seven | [Main theorem](BoundedDisplacementMinimalSeven.lean) · [Verification guide](../notes/bounded-displacement-recurrence-orders.md) |

The [earlier planar modules](planar-triangulation/README.md) prove intermediate results under their own hypotheses. For the completed manuscript use the first row.

## Individual files and statement dependencies

For an OEIS or MathOverflow problem, look for its identifier in the filename. Where both files exist, compare the [statement](oeis-a339053.statement.lean) with the [proof](oeis-a339053.lean) and the [note](../notes/oeis-a339053.md). The [historical proof inventory](../ROOT_RESULTS.md) links earlier submissions to their source questions.

Check the imports before running Lean. Files such as [A146123](OEISA146123.lean) and [A378980](oeis-a378980.lean) import problem statements from the external `OMAStatements` library. Replaying these files requires the corresponding statement modules in the Lean environment. For A378980 the [independent arithmetic check](../checks/README.md) also runs with Python alone.
