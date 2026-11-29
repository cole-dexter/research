# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2` (hypothesis H2 of our reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1`)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Proof branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2` (file `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.lean`, 308620 bytes)
- The local checker accepted the proof. On November 29, 2026, the upstream checker passed at 05:08:59 UTC and GitHub merged PR #60721 at 06:24:50 UTC. The merged proof and the research copy have identical Git blobs. [Checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/46223878390/job/141224442934) · [PR #60721](https://github.com/lefttosolve2/open-math-agents/pull/60721) · [Accepted Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/61f38ea6d69849282f9d5e9186d93b9a96b7e3a6/proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.lean)
- The site ledger credits Cole Dexter and Fable 5.2 at 06:24:47 UTC. The solved feed records one point for this step. [Step ledger](https://lefttosolve.com/api/ledger?pr=60721) · [Solved feed](https://lefttosolve.com/api/solved)
- This certificate segment and its sibling discharge the two hypotheses of the seven-by-sixteen Ramsey gluing reduction. [Parent verification note](RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.md)

## Statement

Propositional. With `baseF` the CNF of the gluing instance (G mask 433344 on 7 vertices against the 16-vertex
graph H; Ramsey clauses and lex-leader symmetry clauses) and `seg1`, `seg2` the explicit clause lists of the
reduction file: every assignment a : N -> Bool satisfying all clauses of `baseF` and of `seg1` satisfies all 1237
clauses of `seg2`. See `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.md` for the context (McKay-Radziszowski's R(4,5) <= 25, the gluing leaf,
and why the refutation is cut into segments).

## Proof

Segment 2 of the resolution refutation: 6484 derived clauses, each a linear chain of binary resolutions
(longest chain 56, 92550 tokens). The file loads the clauses of `baseF` selected by a bit mask together with `seg1`
into a binary-tree clause store, replays the chains (`runSeg`, proved sound: every stored clause stays true
under any assignment satisfying the inputs; each resolution step is validated by `resStep_sound`), and finally
compares the contents of 1237 designated slots with `seg2` (`eqCl`, proved to imply equality). The computation
is discharged by `decide +kernel`. The lists `baseF` and `seg*` are not restated: they are inferred by
unification from the hypothesis, so the proof is checked against exactly the lists of the reduction.

## Originality / assembly

Clause representation, `resStep`, `BTree`, `runChain` and their soundness lemmas are reused from the merged
sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`. New: `runSeg`, `eqCl`,
`checkSeg`, `seg_sound` (replay of a segment that does not end in the empty clause) and the certificate.

## Limitations

A certificate check for one instance; no mathematical content beyond the reduction it belongs to.
