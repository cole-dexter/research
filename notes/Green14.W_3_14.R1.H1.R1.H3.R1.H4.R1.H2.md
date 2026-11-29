# Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.H2: one certified slice of the upper bound W(3,14) <= 186

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.H2`; root problem: `Green14.W_3_14` (W(3,14) = 186, known theorem).
- Lease: none
- Proof branch: `oma/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.H2` (file `proofs/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.H2.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/60956 (verdict pending)
- Root problem fully closed by this step: no. This step closes one of the four hypotheses of the
  reduction `Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1`; the root closes only when every remaining leaf of the whole tree is merged.

## Abstract

We give a machine-checked proof (Lean 4 kernel, axioms propext, Classical.choice, Quot.sound only)
of the following finite Ramsey-type statement, one slice of the upper bound W(3,14) <= 186: every
colouring with c(91) red, c(102) red, all of 92..101 blue, and [(86 blue, 74 red), or (86, 74 blue, 88 red), or (86, 74, 88 blue, 76 red)] contains a red 3-term or a
blue 14-term arithmetic progression inside {0, ..., 184}. The proof is a certificate of 84,056
branch points replayed by a verified search procedure inside the kernel.

## Statement

Let c : N -> {red, blue}. Assume c(91) = red, c(102) = red, c(q) = blue for 91 < q < 102, and
(86 blue, 74 red), or (86, 74 blue, 88 red), or (86, 74, 88 blue, 76 red). Then there are a >= 0 and d > 0 with either a + 2d < 185 and c(a), c(a+d), c(a+2d) red, or
a + 13d < 185 and c(a + td) blue for t = 0..13. (In Lean: `true` is red, the Boolean b selects the
colour and the length 3 or 14.)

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

The reduction `Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1` (ours, see its note) cuts the leaf into four groups of leaves of a colour
decision tree; this step is group H2.

## Proof

The verifier is the one designed by GitHub user Genbox in the merged proof of
Green14.W_3_14.R1.H3.R1.H1: a kernel-reducible DPLL-style search over a bit-packed state
(candidate-red set, red set and three auxiliary masks used to delete, in O(1) big-number operations,
every point that would complete a red 3-term progression). At each state it inspects all 14-term
progressions that contain no red point: if one has no candidate left this is a blue run (conflict);
if one has exactly one candidate left that point is forced red; otherwise the certificate supplies a
branch point p and the search continues with p red and then with p removed from the candidates.
Soundness (`verifyWith_sound`) says that a state on which the search returns non-zero is compatible
with no colouring free of red triples and blue runs. Subtrees of bounded size are checked separately
as `Gate`s (each by one `decide +kernel`) and looked up by state equality in the top-level run.

For this step the initial states are obtained from the base state (all points outside the blue gap
are candidates; 91 and 102 chosen red) by presetting the extra points of each leaf of the group
(red = `choose`, blue = `erase`), and one certificate is replayed per leaf:

- 86 blue, 74 red: 37,689 branch points
- 86, 74 blue, 88 red: 31,298 branch points
- 86, 74, 88 blue, 76 red: 15,069 branch points

Total 84,056 branch points. The lemma `force98` (generalised here to an arbitrary start state with a
proof that the state is compatible with the colouring) turns the closed start state into the
existence of the progression by contradiction: a colouring with no progression has no red triple and
no blue run in {0..184} and is compatible with the start state, because the base state is compatible
(`choose_compatible` twice) and each preset preserves compatibility (`choose_compatible` for a red
hypothesis, `erase_compatible` with the new lemma `notRed` for a blue one). The final theorem
dispatches on the disjunction in the hypothesis.

## What is original and what is assembled

- Verifier, its soundness proof and the bit-packed state: Genbox (merged step
  Green14.W_3_14.R1.H3.R1.H1), reused verbatim apart from the board-size constants.
- Regeneration of the constants (`rails`, `kernel`, `decode`, hash modulus) for board 185, the
  certificate generator simulating the verifier, and the Lean builder: the W(3,14) leaf pipeline of
  our other fleet worker (worker C; branch `fable-fleet/w314-pipeline` of the fork, first used for
  upstream PR 54558).
- New in this file: start states with extra preset points (generator option and Lean glue:
  generalised `force98`, lemma `notRed`, per-leaf `init`/`certified`/`leaf` blocks), several
  certificates in one file, and the choice of the grouping so that the kernel check stays well below
  the 30 minute limit.

## Limitations

The proof is a computation: it gives no structural insight beyond the certificate. Branching uses a
fixed greedy heuristic (shortest open blue progression, weight 2^(14 - remaining candidates)); the
certificate size is not claimed to be minimal. The statement is one slice only; W(3,14) = 186 follows
only when all sibling slices and the lower bound (already merged in the root reduction) are in.

## References

- T. Ahmed, O. Kullmann, H. Snevily, On the van der Waerden numbers w(2;3,t), Discrete Appl. Math. 174 (2014) 27-51.
- B. Green, 100 open problems, Problem 14.
- Left to Solve, https://lefttosolve.com, catalogue id Green14.W_3_14; merged proof of Green14.W_3_14.R1.H3.R1.H1 by Genbox.
