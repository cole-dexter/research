# Green14.W_3_14.R1.H1.R1.H3.R1.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: Green14.W_3_14.R1.H1.R1.H3.R1.H2
- Lease: none
- Proof branch: oma/Green14.W_3_14.R1.H1.R1.H3.R1.H2 (file proofs/Green14.W_3_14.R1.H1.R1.H3.R1.H2.lean, 288,132 bytes)
- DUPLICATE, DO NOT SUBMIT: upstream PR 55484 by sprajs with this exact title was opened while this file was being checked (it was absent when work started).
- Status: Verified locally with tools/oma.sh check (ACCEPTED, 24 min 44 s wall clock on the session container); upstream PR not yet opened

## Statement

Every 2-colouring c of the naturals with c(91) and c(105) red and c(92..104) blue contains,
inside [0,185), a red 3-term arithmetic progression or a blue 14-term arithmetic progression.
One anchored case of the upper bound w(2;3,14) <= 186 (Kouril; Ahmed, Kullmann and Snevily,
On the van der Waerden numbers w(2;3,t)).

## Attribution

The kernel verifier and its soundness proof are those of the merged proof of
Green14.W_3_14.R1.H3.R1.H1 by Genbox, with constants regenerated for a board of 185 points.
The reduction Green14.W_3_14.R1.H1.R1.H3.R1 is by Genbox.

## Proof idea

Same scheme as the sibling leaf H1 (see its notes): candidate set plus red set; a red choice
removes points completing red 3-progressions; a 14-term progression with no red and at most
one candidate gives a conflict or a forced red; otherwise the certificate names a branch
point. Here the certificate has 113,516 branch points in 74 gates under a top tree of 73
branch points; tree height 39.

## What is original

The certificate and its generator (branching rule: in a shortest unsatisfied blue row, the
point maximising short-row weight, then removed candidates). The verifier is not original.

## Limitations

One leaf only. The local check takes close to 25 minutes; if upstream CI is slower than the
session container and has a 30 minute limit, split this leaf on point 86 (red: 33,530
branch points; blue: 80,139) with the published pipeline instead. Siblings H3, H4 and
Green14.W_3_14.R1.H1.R1.H2.R2.H2/H4 are still needed to close w(2;3,14) = 186.
