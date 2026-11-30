# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1` = hypothesis H1 of the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1` (file `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.lean`, 420963 bytes)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1`
- Status: Verified locally with tools/oma.sh check (ACCEPTED); upstream PR not yet opened.
  ORDER MATTERS: the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1` (branch `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1`) must be merged first.
- Root problem fully closed: no. This step closes one cube of the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4` (cube tree: 5 reductions, 10 direct
  step proofs).

## Statement

No assignment a : Nat -> Bool satisfies both the clause list `baseF` of the reduction and the unit clauses
x_(0,3) = 0, x_(0,9) = 0, x_(1,2) = 1, x_(0,10) = 1.
Here `baseF` is the CNF of a gluing instance: the graph G on [7] with edges {03, 14, 05, 15, 25, 16, 26, 36} (mask 466056) cannot be glued to the 16-vertex (4,4)-Ramsey graph H
(mask 0xcb94e332f53ae143a3b6933356490b) into a (4,5)-Ramsey graph: for every 0/1 matrix x (rows = vertices of G, columns = vertices of H,
x_(i,j) = 1 meaning that i and j are adjacent) there is a clique of size 4 or an independent set of size 5 using
vertices of both sides. This is one of the gluing instances in the degree-8 case of R(4,5) = 25
(McKay and Radziszowski, 1995); the reduction isolating this leaf was written by skhakim (as one of four graphs of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2`; the split per graph is the reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1`).
`baseF` consists of the 2020 Ramsey clauses in the variables x_(i,j) (variable number 16 i + j) and 240 lex-leader
symmetry clauses.

## Proof idea

A resolution refutation of `baseF` plus the unit clauses of the cube: 10243 resolution chains, 132991 tokens, at most
2056 clauses alive at any time. The file contains the verified checker (clauses as pairs of bit masks, `resStep`,
`runSteps`, a binary tree of clause slots) and the refutation as a packed token stream; `checkFin` loads the
clauses of `baseF` selected by a bit mask together with the cube's unit clauses, replays every chain and checks
that the last one yields the empty clause; `fin_sound` turns `checkFin ... = true` (proved by `decide +kernel`) into
the statement. The lists `baseF` and the cube are not repeated in this file: they are taken from the hypothesis by
unification, so the kernel evaluates exactly the lists of the reduction.

Tooling: CaDiCaL (the binary shipped with the Lean toolchain) produced LRAT proofs for the instance CNF with the
cube's unit clauses added; untrusted scripts converted them to linear resolution chains, trimmed and
re-derived them, and wrote the Lean files. The pipeline (LRAT conversion, optimiser, Lean templates) is the one of
the fleet's slice-0 worker (fork branch `fable-notes/slice0-r45-pipeline`); the cube-tree splitting and its Lean
templates were added in this session. Nothing produced by these scripts is trusted: the kernel re-checks every
resolution step.

## Originality / assembly

The checker core (`resStep`, `runChain`, `runSteps`, `loadTree`, soundness lemmas) is the text of the merged
sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean` by akhtyamovpavel. New here: `checkFin`/`fin_sound` (a refutation from a
base CNF plus an extra clause list) and the certificate itself.

## Limitations

A computer-found propositional certificate for one cube of one instance; it carries no insight beyond closing
this cube. Kernel checking time is a few minutes.
