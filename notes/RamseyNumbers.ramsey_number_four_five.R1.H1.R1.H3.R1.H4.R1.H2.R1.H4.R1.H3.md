# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3` (hypothesis H3 of our reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1`, which is NOT yet merged upstream)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Proof branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3` (file `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.lean`, 484048 bytes)
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED) against the local
  copy of the reduction; upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/69220 (verdict pending). It can only be submitted after `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.lean`
  (branch `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1`) is merged.
- Root problem fully closed: no. Once `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1` and its 4 steps are merged, the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4` is closed.

## Statement

Propositional. With `baseF` the CNF of the gluing instance (G mask 59186376 on 8 vertices against the 16-vertex
graph H; Ramsey clauses and the unit clauses of the cube) and `seg2`, `seg3` the explicit clause lists of the
reduction file: every assignment a : N -> Bool satisfying all clauses of `baseF` and of `seg2` satisfies all 4184
clauses of `seg3`. See `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.md` for the context (McKay-Radziszowski's R(4,5) <= 25, the gluing leaf,
and why the refutation is cut into segments).

## Proof

Segment 3 of the resolution refutation: 9897 derived clauses, each a linear chain of binary resolutions
(longest chain 66, 134583 tokens). The file loads the clauses of `baseF` selected by a bit mask together with `seg2`
into a binary-tree clause store, replays the chains (`runSeg`, proved sound: every stored clause stays true
under any assignment satisfying the inputs; each resolution step is validated by `resStep_sound`), and finally
compares the contents of 4184 designated slots with `seg3` (`eqCl`, proved to imply equality). The computation
is discharged by `decide +kernel`. The lists `baseF` and `seg*` are not restated: they are inferred by
unification from the hypothesis, so the proof is checked against exactly the lists of the reduction.

## Originality / assembly

Clause representation, `resStep`, `BTree`, `runChain` and their soundness lemmas are reused from the merged
sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`. New: `runSeg`, `eqCl`,
`checkSeg`, `seg_sound` (replay of a segment that does not end in the empty clause) and the certificate.

## Limitations

A certificate check for one instance; no mathematical content beyond the reduction it belongs to.
