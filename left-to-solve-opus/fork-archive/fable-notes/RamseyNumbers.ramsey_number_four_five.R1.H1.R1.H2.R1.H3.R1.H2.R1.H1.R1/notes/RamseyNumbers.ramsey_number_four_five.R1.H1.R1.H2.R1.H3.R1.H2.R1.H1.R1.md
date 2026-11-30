# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.lean`, 60194 bytes), 4 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1`
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED); upstream PR not yet opened.
  ORDER MATTERS: a step needs its reduction merged first, so this file must be merged before the proofs or
  reductions of its hypotheses `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1..H4`.
- Root problem fully closed: no. The whole cube tree of the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1` consists of 4 reductions and 7 direct
  step proofs; once all of them are merged that leaf is closed (the root still has other open leaves).

## Statement and context

The leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1` says that the graph G on [7] with edges {04, 14, 05, 15, 25, 06, 26, 36} (mask 433344) cannot be glued to the 16-vertex (4,4)-Ramsey graph H
(mask 0xcb94e332f53ae143a3b6933356490b) into a (4,5)-Ramsey graph: for every 0/1 matrix x (rows = vertices of G, columns = vertices of H,
x_(i,j) = 1 meaning that i and j are adjacent) there is a clique of size 4 or an independent set of size 5 using
vertices of both sides. This is one of the gluing instances in the degree-8 case of R(4,5) = 25
(McKay and Radziszowski, 1995); the reduction isolating this leaf was written by skhakim (as one of four graphs of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2`; the split per graph is the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1`).

All sibling leaves were closed by replaying a resolution refutation in the Lean kernel. For this instance the
shortest refutation we found is far too long for one proof file (512 KiB limit): the 7 leaves of the cube tree
total 749568 tokens. A segmentation of one refutation was tried first, but the interface clause lists (120-290 KB
each) cannot be repeated in nested reduction files. Splitting on matrix entries needs no interface lists: each
hypothesis is the instance CNF plus a few unit clauses.

Tooling: CaDiCaL (the binary shipped with the Lean toolchain) produced LRAT proofs for the instance CNF with the
cube's unit clauses added; untrusted scripts converted them to linear resolution chains, trimmed and
re-derived them, and wrote the Lean files. The pipeline (LRAT conversion, optimiser, Lean templates) is the one of
the fleet's slice-0 worker (fork branch `fable-notes/slice0-r45-pipeline`); the cube-tree splitting and its Lean
templates were added in this session. Nothing produced by these scripts is trusted: the kernel re-checks every
resolution step.

## This reduction

`baseF` is the CNF of the instance: the 2036 Ramsey clauses of (G, H) in the 112 variables x_(i,j) (variable
number 16 i + j) followed by the 112 lex-leader symmetry clauses (depth 6, for all pairs of automorphisms of G and
H); both lists are computed by functions defined in the file. A clause is a pair (p, n) of bit masks of positive
and negative literals. The hypotheses are:
- H1: no assignment satisfies `baseF` and the unit clauses x_(0,11) = 1. Split again by the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1`.
- H2: no assignment satisfies `baseF` and the unit clauses x_(0,11) = 0, x_(1,0) = 1, x_(3,11) = 1. Split again by the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1`.
- H3: no assignment satisfies `baseF` and the unit clauses x_(0,11) = 0, x_(1,0) = 1, x_(3,11) = 0. Proved directly (branch `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3`).
- H4: no assignment satisfies `baseF` and the unit clauses x_(0,11) = 0, x_(1,0) = 0. Split again by the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1`.
In the Lean text a unit clause x_v = 1 is `(2 ^ v, 0)` and x_v = 0 is `(0, 2 ^ v)`; satisfaction of a clause is spelled
out with Nat.testBit only.

## What `main` proves

`main : H1 -> ... -> H4 -> (the step)`. Given a matrix x without the required clique or independent set, the file
(1) replaces x by a lexicographically maximal element of its Aut(G) x Aut(H)-orbit (`exists_lexmax_orbit`),
(2) builds the assignment a (matrix entries, extended to the auxiliary symmetry variables) and proves that a
satisfies every clause of `baseF` (`ramseyClauses_sound`, `symClausesAux_sound`), and
(3) distinguishes cases on the values a v of the splitting variables; in each case a satisfies the unit clauses of
one cube, contradicting the corresponding hypothesis.
So the semantic bridge from graphs to CNF and the symmetry reduction are proved here; the steps are purely
propositional.

## Originality / assembly

The checker framework (clauses as bit masks, `ramseyClauses`, `symClausesAux`, their soundness lemmas, the
lex-leader argument `exists_lexmax_orbit`) is the text of the merged sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean` by akhtyamovpavel,
with all definitions made `private`. New here: the cube tree, the CNF-level form of the hypotheses (which keeps
the symmetry breaking valid inside every cube), and the proof of `main`.

## Limitations

The cubes were chosen by a frequency heuristic on the refutation of the parent cube, not by a mathematical
argument; the hypotheses are specific to this instance and have no interest beyond closing it.
