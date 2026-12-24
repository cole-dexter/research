# Exact round counts for social golfer schedules with adjacent group sizes

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.social-golfer-adjacent-group-sizesv1) · [DOI 10.5281/zenodo.25615469](https://doi.org/10.5281/zenodo.25615469)

Cole Dexter and GPT 6.2 Astra are the coauthors and owners of the joint edition.

[Joint PDF](almost-uniform-social-golfer.pdf) · [Joint LaTeX](almost-uniform-social-golfer.tex) · [arXiv-format PDF with AI disclosure](arxiv/almost-uniform-social-golfer.pdf) · [arXiv-format LaTeX](arxiv/almost-uniform-social-golfer.tex)

How many rounds can a group schedule accommodate when everyone participates every time and nobody meets the same partner twice? The following five entries of Miller, Valkov and Abel now have matching lower and upper bounds. Their existing schedules supply the lower bounds. Miller and coauthors also published the 13-person schedule as Example 3 in 2021. [Original question, Definition 2 and §7](https://doi.org/10.3390/sym13010013) · [Published bounds, Tables 3 and 4](https://eprints.gla.ac.uk/377866/4/377866_suppl.pdf#page=4)

| People | Groups per round | Previous bounds | Exact maximum |
|---:|---|:---:|---:|
| 13 | Three triples, one quartet | 4–5 | 4 |
| 14 | Two triples, two quartets | 4–5 | 4 |
| 21 | Four quartets, one quintet | 5–6 | 5 |
| 22 | Three quartets, two quintets | 5–6 | 5 |
| 23 | Two quartets, three quintets | 5–6 | 5 |

For $q\ge 3$ and $1\le h<q$, place $q^2-h$ people into $h$ groups of size $q-1$ and $q-h$ groups of size $q$. A schedule lasting $q+1$ rounds requires $q+1-h$ to divide $q$. The proof counts how often each participant appears in a full group and how full groups meet across rounds. For prime-power $q$ where divisibility fails, deleting $h$ collinear points from the affine plane attains the exact maximum of $q$ rounds. At $q=4,h=3$, the divisibility condition holds, but a fifth round would give two disjoint one-factorizations of the complete graph on six vertices. Its six factorizations intersect pairwise. [Proof and 13-person schedule](almost-uniform-social-golfer.pdf)

## Verification

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` proves the divisibility theorem from the group assignments and the no-repeated-pair rule. It also proves that, in a hypothetical five-round schedule on thirteen people, each triple must contain two people who appear in a quartet and one who never does. The paper completes the 13-person upper bound by the one-factorization argument. [Moment arithmetic](../proofs/almost-uniform-social-golfer/ScheduleMoments.lean) · [Design incidence and the obstruction](../proofs/almost-uniform-social-golfer/DesignIncidence.lean) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) The final finite classification is independently checked in Lean. [SixFactorizations.lean](../proofs/almost-uniform-social-golfer/SixFactorizations.lean)

From the repository root, run the proof check with Lean 4.33.1 on PATH and the matching built Mathlib on LEAN_PATH. In a Lake project using that Mathlib, an equivalent command is `lake env sh /path/to/research/proofs/almost-uniform-social-golfer/check.sh`.

```sh
sh proofs/almost-uniform-social-golfer/check.sh
```

The two independent finite checks need Python 3 with its standard library. Run from the research repository.

```sh
python3 checks/almost-uniform-social-golfer/verify.py
python3 checks/almost-uniform-social-golfer/packing_array.py
```

The first command builds the finite-field schedules, checks all group sizes and all pairs, and enumerates the six one-factorizations of the labeled complete graph on six vertices. The five schedules use 60, 72, 170, 190 and 210 distinct pairs, respectively, in increasing order of the number of players. [Schedule and one-factorization checker](../checks/almost-uniform-social-golfer/verify.py)

The second command answers a related finite question in the notation of Stevens and Mendelsohn. With five columns, four symbols and at least three pairwise disjoint rows, the maximum size of a packing array is $\mathrm{pa}(5;4:3)=9$. Choose three disjoint rows in an order. Independent relabeling within each column makes them the constant rows of zeros, ones and twos. There are 136 candidate additional rows. The program lists each compatible subset once and finds 3,180 six-row extensions and no seven-row extensions. Their 2004 Table 4 reported bounds from 9 to 13. Kampel and coauthors’ later classification is for balanced *covering* arrays and starts at 16 rows for alphabet size four and strength two. [Packing-array checker](../checks/almost-uniform-social-golfer/packing_array.py) · [Stevens and Mendelsohn, Table 4](https://doi.org/10.1016/S0304-3975(04)00125-2) · [Balanced covering-array catalogue](https://srd.sba-research.org/data/balca/)
