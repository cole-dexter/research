# Green14.W_3_14.R1.H1.R1.H3.R1.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: Green14.W_3_14.R1.H1.R1.H3.R1.H1
- Lease: none
- Proof branch: oma/Green14.W_3_14.R1.H1.R1.H3.R1.H1 (file proofs/Green14.W_3_14.R1.H1.R1.H3.R1.H1.lean, 267,592 bytes)
- Status: Verified locally with tools/oma.sh check (ACCEPTED, 20 min 22 s wall clock on the session container); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/54558 (verdict pending)

## Statement

Every 2-colouring c of the naturals with c(91) and c(103) red and c(92..102) blue contains,
inside [0,185), a red 3-term arithmetic progression or a blue 14-term arithmetic progression.
This is one anchored case of the upper bound w(2;3,14) <= 186 (Kouril; Ahmed, Kullmann and
Snevily, On the van der Waerden numbers w(2;3,t)).

## Attribution

The kernel verifier (packed natural-number state, row counts by one big multiplication,
gates plus a sparse top tape, and the soundness proof) is the one in the merged proof of
Green14.W_3_14.R1.H3.R1.H1 by Genbox, reused here with its constants regenerated for a board
of 185 points (rails, kernel and blank masks; the index table uses modulus 2621 in place of
2579). The reduction Green14.W_3_14.R1.H1.R1.H3.R1 is by Genbox.

## Proof idea

A state records the points that may still be red and the points known red. Choosing a red
point removes every point completing a red 3-progression with an earlier red. A 14-term
progression with no red point and no candidate left is a conflict; with one candidate left
that point is forced red. Otherwise the certificate names a branch point: first red, then
not red. The certificate has 90,176 branch points, cut into 186 gates (subtrees checked
separately by kernel evaluation) under a top tree of 185 branch points; tree height 38.

## What is original

The certificate and the search that produced it (new C++ generator simulating the verifier
exactly; branching picks, in a shortest unsatisfied blue row, the point maximising removed
candidates and short-row weight), and the regeneration of the verifier constants for
board 185. The verifier design and its soundness proof are not original.

## Limitations

One leaf only. Its siblings H2, H3, H4 and Green14.W_3_14.R1.H1.R1.H2.R2.H4 (and R2.H2,
which has an open PR by AlfredMelson) are still needed to close w(2;3,14) = 186.
PieLord757 has an open reduction PR (53373) splitting this same leaf; this direct proof
makes that split unnecessary.
