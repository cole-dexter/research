# Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H3

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H3
- Root problem: Green14.W_3_14 (the van der Waerden number w(2;3,14) = 186)
- Lease: none
- Proof branch: oma/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H3 (file proofs/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H3.lean, 95411 bytes)
- Defining reduction: Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1 (branch oma/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1, ours, upstream PR pending; this step
  cannot pass upstream before that reduction is merged)
- Status: Verified locally with tools/oma.sh check (ACCEPTED, 6 min 3 s wall clock on the session container); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/60900 (verdict pending)
- Root closed by this step: no. See Limitations.

## Statement

Let c be a 2-colouring of the naturals (true = red, false = blue) with c(91) and c(101) red,
c(92..100) blue, and c(90) and c(84) blue and c(78) red. Then [0,185) contains a red 3-term arithmetic progression or a
blue 14-term arithmetic progression: there are b, a, d with d > 0, a + L d < 185 and
c(a + t d) = b for all t <= L, where L = 2 if b is red and L = 13 if b is blue.

This is one sub-case of the anchored case (91, 101) of the upper bound w(2;3,14) <= 186
(Kouril; Ahmed, Kullmann and Snevily, On the van der Waerden numbers w(2;3,t)). The anchored
case is the step Green14.W_3_14.R1.H1.R1.H3.R1.H3 of the reduction Green14.W_3_14.R1.H1.R1.H3.R1 by Genbox. Our
reduction Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1 splits it by the colours of the points 90, 84 and 78 into four sub-cases:
90 red; 90 blue and 84 red; 90, 84 blue and 78 red; 90, 84, 78 all blue. The three points are
the first three branch points along the all-blue spine of the measured search tree of the
anchored case (191,574 branch points in total, too large for one file under the 30 minute
check limit); the sub-cases need 52,823, 53,208, 21,929 and 63,611 branch points.

## Attribution

The kernel verifier (packed natural-number state, row counts by one big multiplication,
gates plus a sparse top tape, and its soundness proof) is the one in the merged proof of
Green14.W_3_14.R1.H3.R1.H1 by GitHub user Genbox, reused with constants regenerated for a
board of 185 points. The pipeline (certificate generator simulating the verifier exactly,
Lean file builder, constant regeneration; first used for the accepted proof of
Green14.W_3_14.R1.H1.R1.H3.R1.H1, upstream PR 54558) is by our other Fable worker in this
campaign. The reductions above Green14.W_3_14.R1.H1.R1.H3.R1.H3 are by Genbox.

## Proof idea

A state records the points that may still be red and the points known red. Choosing a red
point removes every point completing a red 3-progression with an earlier red point. A
14-term progression with no red point and no candidate left is a conflict; with exactly one
candidate left, that point is forced red. Otherwise the certificate names a branch point,
tried first red, then not red. The initial state is: all points outside 92..100 are
candidates, 91 and 101 are chosen red, and then the preset colours of this sub-case are
applied in order (a blue preset erases the candidate, a red preset is chosen). Soundness of
the initial state uses the verifier's lemmas erase_compatible and choose_compatible once per
preset. The certificate has 21,929 branch points, cut into 45 gates (subtrees checked
separately by kernel evaluation, decide +kernel) under a top tree of 44 branch points;
tree height 33.

## What is original

The split of the anchored case (reduction Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1), the extension of the generator and of
the builder to preset extra red and blue points in the initial state (with the matching
change to the statement and proof of the entry lemma), and this certificate. The verifier
design and its soundness proof are not original, and neither is the base pipeline.

## Limitations

One sub-case of one anchored case. The step Green14.W_3_14.R1.H1.R1.H3.R1.H3 is proved once all four of
Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.H1 .. H4 and the reduction Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1 are merged. Closing w(2;3,14) = 186 also needs
the other open leaves of the Green14.W_3_14 tree.
