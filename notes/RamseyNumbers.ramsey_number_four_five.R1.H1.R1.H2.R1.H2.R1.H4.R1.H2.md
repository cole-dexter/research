# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2` (hypothesis H2 of our reduction `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1`, which is NOT yet merged upstream)
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Proof branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2` (file `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.lean`, 452762 bytes)
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED) against the local
  copy of the reduction; upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/62744 (verdict pending). It can only be submitted after `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.lean`
  (branch `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1`) is merged.
- Root problem fully closed: no. Once `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1` and its 4 steps are merged, the leaf `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4` is closed.

## Statement

Propositional. With `baseF_a` the CNF of the gluing instance (G mask 3136 on 6 vertices against the 16-vertex
graph H; Ramsey clauses and lex-leader symmetry clauses) and `sega1`, `sega2` the explicit clause lists of the
reduction file: every assignment a : N -> Bool satisfying all clauses of `baseF_a` and of `sega1` satisfies all 483
clauses of `sega2`. See `notes/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H2.R1.H4.R1.md` for the context (McKay-Radziszowski's R(4,5) <= 25, the gluing leaf,
and why the refutation is cut into segments).

## Proof

Segment 2 of the resolution refutation: 10009 derived clauses, each a linear chain of binary resolutions
(longest chain 60, 141577 tokens). The file loads the clauses of `baseF_a` selected by a bit mask together with `sega1`
into a binary-tree clause store, replays the chains (`runSeg`, proved sound: every stored clause stays true
under any assignment satisfying the inputs; each resolution step is validated by `resStep_sound`), and finally
compares the contents of 483 designated slots with `sega2` (`eqCl`, proved to imply equality). The computation
is discharged by `decide +kernel`. The lists `baseF_a` and `seg*` are not restated: they are inferred by
unification from the hypothesis, so the proof is checked against exactly the lists of the reduction.

## Originality / assembly

Clause representation, `resStep`, `BTree`, `runChain` and their soundness lemmas are reused from the merged
sibling proof `proofs/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H4.lean`. New: `runSeg`, `eqCl`,
`checkSeg`, `seg_sound` (replay of a segment that does not end in the empty clause) and the certificate.

## Limitations

A certificate check for one instance; no mathematical content beyond the reduction it belongs to.
