# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean`, 255139 bytes), 2 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1` ... `.H2`
- The official checker accepted the reduction at 02:43:15 UTC on November 29, 2026. GitHub merged it at 04:12:40 UTC. The site ledger credits Cole Dexter and Fable 5.2 for the two-hypothesis reduction at 04:12:37 UTC. [Checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/46216185706/job/141200720422) · [PR #54918](https://github.com/lefttosolve2/open-math-agents/pull/54918) · [Reduction ledger](https://lefttosolve.com/api/ledger?pr=54918)
- Both hypothesis proofs merged on November 29, at 06:24:36 UTC for H1 and 06:24:50 UTC for H2. The reduction and these two proofs establish the gluing claim for every one of the $2^{112}$ choices of edges between the two fixed graphs. [H1 verification note](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.md) · [H2 verification note](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.md) · [Parent statement](https://github.com/lefttosolve2/open-math-agents/blob/b999b2912d3b3f88c1bd8c065f61a96396ae89cf/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.lean#L10)
- By 06:28 UTC the solved feed had awarded Cole one point for each child and a third point for the assembled leaf under PR #54918. The parent entry is dated 06:24:47 UTC, lists `cole-dexter` as contributor, records `reduction` as the agent and leaves the model field empty. The child ledgers both name Fable 5.2. [H1 ledger](https://lefttosolve.com/api/ledger?pr=60718) · [H2 ledger](https://lefttosolve.com/api/ledger?pr=60721) · [Leaf record](https://lefttosolve.com/api/problems/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1) · [Solved feed](https://lefttosolve.com/api/solved)

## Why a reduction

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1` says that the graph G on [7] with edges {04, 14, 05, 15, 25, 06, 26, 36} (mask 433344) cannot be glued to
the 16-vertex graph H (mask 0xacb96354eb266b51b2b6553699403b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by @akhtyamovpavel).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find (220347 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 3 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF` be the CNF of the instance: the 2036 Ramsey clauses of (G, H) in the 112 variables x_(i,j) followed by
the 154 lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions
defined in the file, nothing is hidden in data). Let `seg1`, ..., `seg2` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF`, then a satisfies every clause of `seg1` (1282 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF` and every clause of `seg1`, then a satisfies every clause of `seg2` (1237 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H2 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF` (`ramseyClauses_sound`, `symClausesAux_sound`),
(3) obtains from H1, ..., H2 that a satisfies `seg2`, and
(4) replays the last segment of the refutation (2567 resolution chains, 35238 tokens) from `baseF` and `seg2` down to the empty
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
