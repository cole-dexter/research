# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.lean`, 179298 bytes), 2 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1` ... `.H2`
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED); upstream PR not yet opened.
  ORDER MATTERS: this reduction must be merged before the proofs of `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1..H2` can be submitted
  (a step needs its reduction merged first).
- Root problem fully closed: no. With this reduction and its 2 step proofs the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1` is closed.

## Why a reduction

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1` says that the graph G on [8] with edges {04, 14, 24, 05, 15, 35, 06, 16, 26, 36, 07, 17, 27, 37} (mask 31960512) cannot be glued (in either of the two cubes of the step) to
the 16-vertex graph H (mask 0xacb96354eb266b51b2b6553699403b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by akhtyamovpavel).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find (152967 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 3 consecutive segments, one per file.

## The step is a conjunction of two cubes

The step being reduced is the conjunction of two statements about colourings `rows : Fin 8 → Fin 16 → Bool`:
(A) if the 4 x 4 block {0,1,6,7} x {0,3,4,5} is entirely blue (16 entries equal to `false`), a monochromatic
configuration exists; (B) the same conclusion when x_(0,0) = x_(0,3) = x_(0,4) = 1. Cube (A) has a short
refutation (6,939 tokens), which is replayed entirely inside `main` of the reduction file (definitions
`baseFA`, `checkFinalA`, lemma `glue_allA`); it needs no hypothesis. Cube (B) is the one whose refutation is cut
into segments; the hypotheses H1, H2 and everything said below about `baseF` and `seg_k` concern cube (B) only.
`main` proves the conjunction: (A) directly, (B) from H1 and H2 plus the last segment.

Tooling: the certificates were generated with the pipeline written by the fleet's slice-0 worker (fork branch
`fable-notes/slice0-r45-pipeline`: CaDiCaL LRAT proofs converted to linear resolution chains, re-derivation
optimiser, segmenter and Lean templates), extended in this session by a generator for this two-cube shape. The
verified checker text comes from akhtyamovpavel's merged proof of `...R1.H1.R1.H2.R1.H4.R1.H4`.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the 2584 Ramsey clauses of (G, H) in the 128 variables x_(i,j) followed by
the 3 unit clauses of the cube x_(0,0) = 1, x_(0,3) = 1, x_(0,4) = 1 (no symmetry breaking is used here: the cube is not invariant). Let `seg1`, ..., `seg2` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF`, then a satisfies every clause of `seg1` (1457 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg1`, then a satisfies every clause of `seg2` (936 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H2 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1)-(2) builds the assignment a from the matrix entries and proves that a satisfies every clause of `baseF`
(`ramseyClauses_sound` for the Ramsey clauses, the cube hypotheses for the unit clauses),
(3) obtains from H1, ..., H2 that a satisfies `seg2`, and
(4) replays the last segment of the refutation (747 resolution chains, 13545 tokens) from `baseF` and `seg2` down to the empty
clause by kernel computation (`decide +kernel`), a contradiction.
So the reduction does real work: the symmetry reduction, the semantic bridge from graphs to CNF, and the final
part of the refutation are all proved here; what is left to the steps is purely propositional.

## Originality / assembly

The checker framework (clauses as bit masks, `resStep`, `runSteps`, lex-leader soundness, `ramseyClauses`) is the
one of the merged sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`
(all definitions made `private`, as the reduction format requires). New here: the idea of cutting one resolution
refutation into kernel-checkable segments with explicit interface clause lists, the lists themselves, the final
segment, and the proof of `main`. The refutation was found with CaDiCaL 2.1.2 and post-processed (re-derivation,
trimming, absorption of single-use lemmas) by our own untrusted scripts.

## Limitations

The hypotheses are certificates' interfaces, not human-meaningful lemmas: they are specific to this instance and
have no interest beyond closing it. A cube split (e.g. on x_(1,0)) would be more readable; the segment split was
chosen because it gives exact control of the file sizes.
