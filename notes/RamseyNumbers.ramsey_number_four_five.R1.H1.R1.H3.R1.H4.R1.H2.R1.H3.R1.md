# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.lean`, 406001 bytes), 3 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1` ... `.H3`
- Left to Solve credited Cole Dexter and Fable 5.2 with this reduction on November 29, 2026 at 05:34:36 UTC. The upstream checker compiled the Lean file and audited its axioms. [Merged PR #58852](https://github.com/lefttosolve2/open-math-agents/pull/58852) · [Official ledger](https://lefttosolve.com/api/ledger?pr=58852) · [Checker result](https://github.com/lefttosolve2/open-math-agents/actions/runs/46221643184/job/141217445982)
- The reduction proves this gluing case conditional on 3 earlier resolution segments. Separate PRs were submitted for those hypotheses and were open at the November 29 status check. [H1, #65201](https://github.com/lefttosolve2/open-math-agents/pull/65201) · [H2, #65207](https://github.com/lefttosolve2/open-math-agents/pull/65207) · [H3, #65211](https://github.com/lefttosolve2/open-math-agents/pull/65211)

## Why a reduction

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3` says that the graph G on [8] with edges {03, 04, 14, 05, 15, 25, 16, 26, 36, 27, 37, 47} (mask 59186376) cannot be glued, inside the cube x_(0,0) = 1, x_(0,3) = 0, x_(0,4) = 1, to
the 16-vertex graph H (mask 0xacb96354eb266b51b2b6553699403b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by @akhtyamovpavel).
Earlier sibling proofs replay resolution refutations in the Lean kernel. For this instance the shortest
refutation we could find (385055 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 4 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the 2544 Ramsey clauses of (G, H) in the 128 variables x_(i,j) followed by
the 3 unit clauses of the cube x_(0,0) = 1, x_(0,3) = 0, x_(0,4) = 1 (no symmetry breaking is used here: the cube is not invariant). Let `seg1`, ..., `seg3` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF`, then a satisfies every clause of `seg1` (2031 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg1`, then a satisfies every clause of `seg2` (2997 explicit clauses).
- H3: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg2`, then a satisfies every clause of `seg3` (2386 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H3 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1)-(2) builds the assignment a from the matrix entries and proves that a satisfies every clause of `baseF`
(`ramseyClauses_sound` for the Ramsey clauses, the cube hypotheses for the unit clauses),
(3) obtains from H1, ..., H3 that a satisfies `seg3`, and
(4) replays the last segment of the refutation (2736 resolution chains, 39997 tokens) from `baseF` and `seg3` down to the empty
clause by kernel computation (`decide +kernel`), a contradiction.
The reduction verifies the passage from the graph constraints to the CNF and the final resolution segment. The three prescribed entries of the first row enter as unit clauses. The preceding segments are the hypotheses listed above.

## Originality / assembly

The checker framework (clauses as bit masks, `resStep`, `runSteps`, `ramseyClauses`) is the
one of the merged sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`
(all definitions made `private`, as the reduction format requires). For this gluing case, the file gives the explicit lists of clauses at the segment boundaries, the final resolution segment, and the proof of `main`. The refutation was found with CaDiCaL 2.1.2 and post-processed (re-derivation,
trimming, absorption of single-use lemmas) by our own untrusted scripts.

## Limitations

The hypotheses are certificates' interfaces, not human-meaningful lemmas: they are specific to this instance and
have no interest beyond closing it. A cube split (e.g. on x_(1,0)) would be more readable; the segment split was
chosen because it gives exact control of the file sizes.
