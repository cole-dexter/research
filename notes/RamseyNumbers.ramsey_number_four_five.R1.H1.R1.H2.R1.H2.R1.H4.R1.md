# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.lean`, 276545 bytes), 4 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1`; the proofs of its hypotheses are on `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1` ... `.H4`
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED); upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/56828 (verdict pending).
  ORDER MATTERS: this reduction must be merged before the proofs of `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1..H4` can be submitted
  (a step needs its reduction merged first).
- Root problem fully closed: no. With this reduction and its 4 step proofs the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4` is closed.

The step lists two graphs; each has its own refutation, cut into three segments (two hypotheses + the final segment in `main`).

---

## Instance a (graph mask 3136): hypotheses H1, H2



The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4` says that the graph G on [6] with edges {04, 05, 15} (mask 3136) cannot be glued to
the 16-vertex graph H (mask 0xcb94e332f53ae143a3b6933356490b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by the author of its reduction file).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find (283270 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 3 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF_a` be the CNF of the instance: the 1836 Ramsey clauses of (G, H) in the 96 variables x_(i,j) followed by
the 682 lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions
defined in the file, nothing is hidden in data). Let `sega1`, ..., `sega2` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H1: for every assignment a, if a satisfies every clause of `baseF_a`, then a satisfies every clause of `sega1` (1788 explicit clauses).
- H2: for every assignment a, if a satisfies every clause of `baseF_a` and every clause of `sega1`, then a satisfies every clause of `sega2` (483 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H2 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF_a` (`ramseyClauses_sound`, `symClausesAux_sound`),
(3) obtains from H1, ..., H2 that a satisfies `sega2`, and
(4) replays the last segment of the refutation (539 resolution chains, 6649 tokens) from `baseF_a` and `sega2` down to the empty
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


---

## Instance b (graph mask 6208): hypotheses H3, H4



The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4` says that the graph G on [6] with edges {04, 15, 25} (mask 6208) cannot be glued to
the 16-vertex graph H (mask 0xcb94e332f53ae143a3b6933356490b) into a (4,5)-Ramsey graph (statement and context: see the notes of the
sibling leaves, e.g. `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.md`; the theorem is
McKay-Radziszowski 1995; the reduction isolating this leaf was written by the author of its reduction file).
All siblings were proved by replaying a resolution refutation in the Lean kernel. For this instance the shortest
refutation we could find (278039 tokens) does not fit into one proof file (512 KiB limit, about 155 000
tokens). The refutation is therefore cut into 3 consecutive segments, one per file.

## Statement of the hypotheses

Let `baseF_b` be the CNF of the instance: the 1760 Ramsey clauses of (G, H) in the 96 variables x_(i,j) followed by
the 496 lex-leader symmetry clauses (same construction as in the sibling leaves; both are computed by functions
defined in the file, nothing is hidden in data). Let `segb1`, ..., `segb2` be explicit lists of clauses (pairs of bit
masks: positive literals, negative literals) written in the file.
- H3: for every assignment a, if a satisfies every clause of `baseF_b`, then a satisfies every clause of `segb1` (1375 explicit clauses).
- H4: for every assignment a, if a satisfies every clause of `baseF_b` and every clause of `segb1`, then a satisfies every clause of `segb2` (619 explicit clauses).
A clause (p, n) is satisfied by a when p and n are disjoint and some variable v has bit v set in p with a v = true or
bit v set in n with a v = false; this is spelled out in the hypotheses with Nat.testBit only, so the steps do not
depend on any private definition of the file.

Mathematically: `seg_k` is the set of derived clauses of the refutation that are still needed after its k-th cut
(the "live" learned clauses), so H_k is a self-contained propositional implication between explicit CNFs.

## What `main` proves

`main : H1 -> ... -> H2 -> (the step)`. Given a hypothetical gluing x without K_4 / independent 5-set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (lemma `exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF_b` (`ramseyClauses_sound`, `symClausesAux_sound`),
(3) obtains from H1, ..., H2 that a satisfies `segb2`, and
(4) replays the last segment of the refutation (491 resolution chains, 6395 tokens) from `baseF_b` and `segb2` down to the empty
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
