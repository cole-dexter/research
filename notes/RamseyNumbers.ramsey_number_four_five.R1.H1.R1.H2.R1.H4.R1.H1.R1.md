# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean`, 501827 bytes), 3 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1` ... `.H3`
- Left to Solve credited Cole Dexter and Fable 5.2 with this reduction on November 29, 2026 at 06:06:42 UTC. The upstream checker compiled the Lean file and audited its axioms. [Merged PR #59536](https://github.com/lefttosolve2/open-math-agents/pull/59536) · [Official ledger](https://lefttosolve.com/api/ledger?pr=59536) · [Checker result](https://github.com/lefttosolve2/open-math-agents/actions/runs/46222498699/job/141220137593)
- The reduction proves this gluing case conditional on 3 earlier resolution segments. Separate PRs were submitted for those hypotheses and were open at the November 29 status check. [H1, #66994](https://github.com/lefttosolve2/open-math-agents/pull/66994) · [H2, #66998](https://github.com/lefttosolve2/open-math-agents/pull/66998) · [H3, #66999](https://github.com/lefttosolve2/open-math-agents/pull/66999)

## Why a reduction

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H1` says that the graph G on [8] with edges {04, 14, 05, 15, 25, 06, 16, 26, 36, 07, 17, 27, 37} (mask 31956160) cannot be glued to
the 16-vertex graph H (mask 0xcb94e332f53ae143a3b6933356490b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by @skhakim).
Earlier sibling proofs replay resolution refutations in the Lean kernel. For this instance the shortest
refutation we could find (447922 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 4 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the 2700 Ramsey clauses of (G, H) in the 128 variables x_(i,j) followed by
the 1008 lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions
defined in the file, nothing is hidden in data). Let `seg1`, ..., `seg3` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF`, then a satisfies every clause of `seg1` (2348 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg1`, then a satisfies every clause of `seg2` (2629 explicit clauses).
- H3: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg2`, then a satisfies every clause of `seg3` (1676 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H3 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF` (`ramseyClauses_sound`, `symClausesAux_sound`),
(3) obtains from H1, ..., H3 that a satisfies `seg3`, and
(4) replays the last segment of the refutation (2831 resolution chains, 44763 tokens) from `baseF` and `seg3` down to the empty
clause by kernel computation (`decide +kernel`), a contradiction.
The reduction verifies the symmetry reduction, the passage from graph constraints to the CNF, and the final resolution segment. The preceding segments are the hypotheses listed above.

## Originality / assembly

The checker framework (clauses as bit masks, `resStep`, `runSteps`, lex-leader soundness, `ramseyClauses`) is the
one of the merged sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`
(all definitions made `private`, as the reduction format requires). For this gluing case, the file gives the explicit lists of clauses at the segment boundaries, the final resolution segment, and the proof of `main`. The refutation was found with CaDiCaL 2.1.2 and post-processed (re-derivation,
trimming, absorption of single-use lemmas) by our own untrusted scripts.

## Limitations

The hypotheses are certificates' interfaces, not human-meaningful lemmas: they are specific to this instance and
have no interest beyond closing it. A cube split (e.g. on x_(1,0)) would be more readable; the segment split was
chosen because it gives exact control of the file sizes.
