# RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1 (reduction)

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction: `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1` of the step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1` (file `reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.lean`, 2910 bytes), 4 hypotheses
- Root problem: `RamseyNumbers.ramsey_number_four_five` (R(4,5) = 25)
- Lease: none
- Branch: `oma/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1`
- Status: Verified locally with the checker of tools/oma.sh check (tools/check.sh, verdict ACCEPTED); upstream PR not yet opened.
  ORDER MATTERS: this reduction must be merged before the reductions of its hypotheses `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1..H4`.
- Root problem fully closed: no.

## Statement and context

The step `RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1` (hypothesis of a reduction written by skhakim) says: for each of the four graphs g on 7 vertices with
masks 236608, 332992, 368064, 396480 and every 7 x 16 matrix w of 0/1 entries, gluing g to the 16-vertex (4,4)-Ramsey graph with mask
0xcb94e332f53ae143a3b6933356490b through w creates a clique of size 4 or an independent set of size 5. These are
gluing instances of the degree-8 case of R(4,5) = 25 (McKay and Radziszowski, 1995).

## The reduction

H1, ..., H4 are the same statement for one graph each (the mask written as a literal). `main` is the case
distinction over the list of four masks; it contains no mathematics. The reason for the split is size: each
instance needs a resolution refutation of several hundred thousand tokens, which is then cut into cubes by a
further reduction per graph (`RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.Hj.R1`, CNF-level case split with lex-leader symmetry breaking) and
replayed in the Lean kernel by the step proofs below it. One reduction may declare at most four hypotheses, so
the four graphs have to be separated before any of them can be split into cubes.

## Originality / assembly

Nothing original here: a bookkeeping split of a hypothesis written by skhakim into its four instances.

## Limitations

The hypotheses are as hard as the corresponding quarter of the step; all the work is in the files below them.
