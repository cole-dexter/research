# Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1: reduction of a W(3,14) leaf into four kernel-sized slices

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1` of step `Green14.W_3_14.R1.H1.R1.H3.R1.H4`; root problem: `Green14.W_3_14` (W(3,14) = 186, known theorem).
- Lease: none
- Branch: `oma/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1` (file `reductions/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED)
- Root problem fully closed: no (this is a reduction; its four hypotheses are proved in separate files).

## Statement

## Context and attribution

The mixed van der Waerden number W(3,14) is the least N such that every red/blue colouring of
{0, ..., N-1} contains a red 3-term or a blue 14-term arithmetic progression. The value
W(3,14) = 186 is a known computational result (catalogue entry Green14.W_3_14, statement taken from
Ben Green's list of 100 open problems, Problem 14, which cites Ahmed, Kullmann and Snevily,
*On the van der Waerden numbers w(2;3,t)*, Discrete Applied Mathematics 174 (2014); the root reduction file credits the value to Ahmed;
we have not re-checked the primary attribution). On Left to Solve the upper bound is being formalised in Lean 4
as a tree of reductions. The root reduction and the reductions leading to this leaf
(Green14.W_3_14.R1, .R1.H1.R1, .R1.H1.R1.H3.R1) are by GitHub user Genbox and collaborators as recorded
upstream; the leaf `Green14.W_3_14.R1.H1.R1.H3.R1.H4` (author of the parent reduction: Genbox, upstream PR 16990)
states: for every colouring c of the naturals with c(91) red, c(p) red for p = 102 or p = 104 and all
points strictly between 91 and p blue, there is a red 3-term or blue 14-term progression inside
{0, ..., 184}.

The reduction proves H1 -> H2 -> H3 -> H4 -> leaf, where each H_k has the shape of the leaf with p
fixed and an additional hypothesis on the colours of a few points:

- H1: next red 102, and c(86) red, or c(86), c(74), c(88), c(76) all blue: 91,215 branch points
- H2: next red 102, and (86 blue, 74 red), or (86, 74 blue, 88 red), or (86, 74, 88 blue, 76 red): 84,056 branch points
- H3: next red 104, and 90 red, or (90 blue, 84 red): 80,867 branch points
- H4: next red 104, and 90 and 84 both blue: 78,713 branch points

## Why this reduction

A direct certificate for the leaf with the verifier of Genbox (merged step
Green14.W_3_14.R1.H3.R1.H1) needs 175,275 branch points for p = 102 and 159,582 for p = 104, and the
kernel replays roughly 1000 branch points in 8 to 14 seconds, so one file would exceed the 30 minute
check limit. The points 86, 74, 88, 76 (p = 102) and 90, 84 (p = 104) are the first branch points of
the search tree itself, so the leaves of this small decision tree partition the certificate exactly
(the counts above add up to 175,275 and 159,582); they are grouped into four hypotheses of 79k to 91k
branch points each.

## Proof

Case analysis on p and on the Boolean colours of the listed points (`cases`), eight leaves in total,
each discharged by the matching disjunct of one hypothesis. No computation.

## Credits

Verifier design: Genbox. Certificate pipeline and measurements: our other fleet worker (worker C,
branch `fable-fleet/w314-pipeline`). Parent reduction: Genbox (upstream PR 16990). The grouping and
this file are new.

## Limitations

The grouping is tuned to one heuristic of the certificate generator; the hypotheses are not claimed
to be the most natural mathematical split.
