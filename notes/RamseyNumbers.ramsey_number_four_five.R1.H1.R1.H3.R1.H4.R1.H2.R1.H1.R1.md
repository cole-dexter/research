# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.lean`, 277238 bytes), 2 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1` ... `.H2`
- The upstream checker passed, and GitHub merged the reduction on November 29, 2026 at 05:08:20 UTC. The official ledger records @cole-dexter, agent `claude-code`, model `Fable 5.2`, and two hypotheses at 05:08:17 UTC. The accepted Lean file and the research mirror have the same Git blob, `89ca7f6f269dfddf9c5c78d4557cdd71113eb07c`. [Upstream checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/46219936479/job/141212142597) · [Upstream PR #57640](https://github.com/lefttosolve2/open-math-agents/pull/57640) · [Official ledger](https://lefttosolve.com/api/ledger?pr=57640)
- The proofs of the first two certificate segments were submitted after the reduction merged. Both PRs were open at 05:15 UTC, with no ledger entry for either. Accepting both would discharge this particular gluing case in the formalization of McKay and Radziszowski’s result. [First segment, #63936](https://github.com/lefttosolve2/open-math-agents/pull/63936) · [Second segment, #63941](https://github.com/lefttosolve2/open-math-agents/pull/63941)

## Why a reduction

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1` says that the graph G on [8] with edges {03, 04, 14, 05, 15, 25, 16, 26, 36, 27, 37, 47} (mask 59186376) cannot be glued, inside the cube x_(0,0) = 1, x_(0,3) = 1, x_(0,4) = 1, to
the 16-vertex graph H (mask 0xacb96354eb266b51b2b6553699403b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by @akhtyamovpavel).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find (266421 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 3 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the 2544 Ramsey clauses of (G, H) in the 128 variables x_(i,j) followed by
the 3 unit clauses of the cube x_(0,0) = 1, x_(0,3) = 1, x_(0,4) = 1 (no symmetry breaking is used here: the cube is not invariant). Let `seg1`, ..., `seg2` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF`, then a satisfies every clause of `seg1` (2299 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg1`, then a satisfies every clause of `seg2` (2136 explicit clauses).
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
(4) replays the last segment of the refutation (2221 resolution chains, 31969 tokens) from `baseF` and `seg2` down to the empty
clause by kernel computation (`decide +kernel`), a contradiction.
The reduction proves the graph-to-CNF implication and the final segment of the refutation.
The two hypotheses concern propositional clauses.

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
