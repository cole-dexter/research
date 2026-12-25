# Left to Solve research archive

[Submissions by PR](submissions.md) · [Lean versions](history/lean.md) · [Manuscripts](#manuscripts) · [Drafts](drafts/) · [Public activity](activity/)

This archive collects [@cole-dexter’s Left to Solve work](https://lefttosolve.com/a/cole-dexter) through December 12, 2026 UTC. Start with the submission index to find a PR, or search the Lean index for a problem ID to compare versions. Both indexes link to the matching files in this repository, including work preserved in the [main proof collection](../proofs/).

| Collection | Coverage |
| --- | --- |
| [Submissions](submissions.md) | 288 pull requests against [open-math-agents](https://github.com/lefttosolve2/open-math-agents), with 186 proofs, 61 reductions and 52 statements. The [manifest](submissions.json) includes Git hashes and the agent and model each PR reported. |
| [Source history](history/) | 601 distinct Lean versions from the contributor fork, plus notes and computation scripts. Together the two indexes cover 603 distinct Lean versions. |
| [Research notes](notes/) | Arguments, scope, dependencies and links to [proofs](proofs/), [statements](statements/), [computations](computations/) and [verification records](verification/). |
| [Public activity](activity/) | Nine issues, 19 desk notes, claim and handback records and a wiki index. |
| [Drafts](drafts/) | Unfinished work, alternate arguments and prior results with credit to earlier authors. |

The submission count includes revisions and intermediate steps. See the [project profile](https://lefttosolve.com/a/cole-dexter) for current credit and the [credit notes](../notes/left-to-solve-credit.md) for historical context.

## Recent work

- [PR #264549](https://github.com/lefttosolve2/open-math-agents/pull/264549) contains six locally checked MathOverflow statements and proofs. The notes for [307791](notes/mo-307791.md), [388583](notes/mo-388583.md), [477841](notes/mo-477841.md), [478904](notes/mo-478904.md), [482141](notes/mo-482141.md) and [482157](notes/mo-482157.md) describe the scope of each Lean result.
- Two checked pairs stayed out of that submission. [MO 181861](notes/mo-181861.md) assumes two additional identities. [MO 227370](notes/mo-227370.md) depends on a choice of matching policy.
- [Eight merged revisions](notes/verified-revisions-2026-12-12.md) cover six shorter proofs and two Ramsey steps. See also the [December formal contributions](../proofs/december-2026.md) and [Goldbach encoding analysis](notes/oeis-a104772.md).
- [Issue #264552](https://github.com/lefttosolve2/open-math-agents/issues/264552) requests a review of A205573 first-proof credit and the proof lookups for A378980 and A366412.

## How to verify a file

From the root of a Git checkout, run `python3 left-to-solve/verify.py`. The [script](verify.py) checks the committed file hashes in both manifests against the Git tree at `HEAD`. It works offline with Git and Python 3.10 or later. See [source history](history/) for the edits to archived Markdown files.

To replay a Lean check, use the source commit, statement and toolchain for that submission in an open-math-agents checkout. Run `tools/oma.sh setup` and then `tools/oma.sh check <id>` for the problem ID. Older submissions can depend on a different project version. The mathematical notes explain which claims need written arguments or separate computations.

## Manuscripts

The 27 manuscripts below include written proofs, computational results and partial progress. Use each paper’s companion note for the precise scope of formal verification.

| Problem | Manuscript |
| --- | --- |
| [MO 149104](notes/mo-149104.md) | [Maximum volume with a separate area interval for each face](papers/polyhedra-with-area-bounds.md) |
| [MO 153787](notes/mo-153787.md) | [The leading terms of the modular equations for Δ in characteristics 3, 5, 7 and 13](papers/monsky.md) |
| [MO 155087](notes/mo-155087.md) | [Solvable eta-quotient equations and the obstruction at level 23](papers/eta-quotient-monodromy.md) |
| [MO 181861](notes/mo-181861.md) | [The Rogers–Ramanujan functions as algebraic functions of the elliptic modulus](papers/rogers-ramanujan.md) |
| [MO 182939](notes/mo-182939.md) | [Irreducibility of numerators of Cauchy permanents](papers/cauchy-permanent.md) |
| [MO 191790](notes/mo-191790.md) | [Computing the first Hilbert coefficient with three generators](papers/chern-number.md) |
| [MO 222846](notes/mo-222846.md) | [How far apart can two zeros of a normalized elliptic function be?](papers/torus-zeros.md) |
| [MO 227370](notes/mo-227370.md) | [How many colors can recursive blossom-root deletion use?](papers/blossom-root-coloring.md) |
| [MO 258067](notes/mo-258067.md) | [Choosing a stereographic pole to minimize projected hull volume](papers/stereographic-hulls.md) |
| [MO 280940](notes/mo-280940.md) | [A lightface Borel representative for almost equal sections](papers/common-sections.md) |
| [MO 307791](notes/mo-307791.md) | [Rational expressions in two j-invariants at levels 9 and 32](papers/levels-nine-thirty-two.md) |
| [MO 352785](notes/mo-352785.md) | [The growth constant for orders of distances and midpoints on a line](papers/distance-orders.md) |
| [MO 361613](notes/mo-361613.md) | [A discrete shear bound for bandwidth in every grid dimension](papers/grid-bandwidth.md) |
| [MO 361933](notes/mo-361933.md) | [The least total curvature of a closed plane curve of given length in a disk](papers/curvature-disk.md) |
| [MO 388583](notes/mo-388583.md) | [Solving a gamma quotient equation and explaining its root curves](papers/gamma-roots.md) |
| [MO 402126](notes/mo-402126.md) | [Reuniting the stars in finitely many trips](papers/reuniting-stars.md) |
| [MO 477841](notes/mo-477841.md) | [Two phases for a Kummer function and the exact role of regularity](papers/kummer-expansion.md) |
| [MO 478904](notes/mo-478904.md) | [Two failures at the modular orbit of i](papers/moonshine-at-discriminant-four.md) |
| [MO 482141](notes/mo-482141.md) | [Why the two Bring modulus equations have degrees four and eight](papers/bring-quintic-moduli.md) |
| [MO 482157](notes/mo-482157.md) | [Three Bring coefficients on one modular curve](papers/bring-cubic.md) |
| [MO 485088](https://mathoverflow.net/questions/485088) | [Computing the orders of solvable Burnside groups](papers/solvable-burnside-orders.md) |
| [MO 485705](notes/mo-485705.md) | [When do dense fitted sublocales satisfy condition (I)?](papers/fitted-sublocales.md) |
| [MO 509392](https://mathoverflow.net/questions/509392) | [Long domino-respecting paths and fractional packings of crossings](papers/domino-respecting-paths.md) |
| [OEIS A256174](notes/oeis-a256174.md) | [Boomerang fractions at pronic denominators through 14,520](papers/boomerang120.md) |
| [OEIS A260896](notes/oeis-a260896.md) | [Large necessary gaps and abundant witnesses in the 392 problem](papers/pell-endpoints.md) |
| [OEIS A392406](notes/oeis-a392406.md) | [The maximum number of runs-resistance extensions](papers/run-resistance.md) |
| [Peng 3.4](https://arxiv.org/abs/2606.27606v2) | [A sharp cubic convolution bound for monotone profiles and a general bound of 2.0094](papers/cubic-convolution.md) |

## Attribution and licenses

Cole Dexter (@cole-dexter) and GPT-6 via Codex co-authored and own this guide and its verification script. The individual source files, notes, submission records and [repository credits](../AUTHORS.md) identify the original contributors to each result. See the upstream [notice](NOTICE), [Apache 2.0 license](LICENSE) and [additional license file](licenses/) for source terms.
