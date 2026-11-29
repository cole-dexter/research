# w(3,15) <= 218, endpoint case with 107 blue, 105 blue, 123 blue, 125 blue, 103 blue: a kernel-checked search certificate

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step: `Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H4`; root problem `Green14.W_3_15` (known theorem, Ahmed-Kullmann-Snevily)
- Lease: none
- Proof branch: `oma/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H4` (file `proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H4.lean`)
- Depends on: the reduction `Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1` (branch `oma/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1`), which is NOT merged upstream
  yet. The proof imports its module, so the upstream PR for this step can only pass after the
  reduction is merged.
- Status: Verified locally with tools/oma.sh check (ACCEPTED), with the reduction file present
  in the working tree; upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/59010 (verdict pending)
- Root closed? No single step closes it. H1..H4 of this reduction together close
  `Green14.W_3_15.R1.H2.R1.H2.R2.H3` and therefore `Green14.W_3_15.R1.H2.R1.H2`.

## Statement

Let r be a 2-colouring of {0,...,216} with 108 and 122 red, 109..121 blue, 107 blue, 105 blue, 123 blue, 125 blue, 103 blue,
no red 3-term arithmetic progression and no blue 15-term arithmetic progression. Then for some
d in 1..15 the 14 positions 217 - 14d, ..., 217 - d are all blue.

## Proof

Extend r by a blue point at 217. The conclusion fails exactly when no blue 15-term progression
ends at 217, so it suffices to show that no colouring of 0..217 with the given values avoids
red 3-term and blue 15-term progressions (this step is `endpoint_blocked_blue` and `force122`).

That is shown by exhaustive search. The state records which sites may still be red. A 15-term
progression with no such site is a contradiction. One with a single such site forces it red. A
red site p removes every site that would complete a red 3-term progression with p and an
earlier red site. When nothing is forced, the certificate names a site and both colours are
explored. The search for this case has 107785 branch points. The kernel checks it in 90 blocks
of at most 2,000 branch points (the gates), each by `decide +kernel`, and one top-level pass
that treats the gates as closed states.

## Context and attribution

- w(3,15) = 218 (every 2-colouring of 218 consecutive integers has a red 3-term or a blue
  15-term arithmetic progression) was computed by T. Ahmed, O. Kullmann and H. Snevily,
  *On the van der Waerden numbers w(2; 3, t)*, Discrete Appl. Math. 174 (2014), 27-51.
  The Left to Solve statement `Green14.W_3_15` is the upper bound.
- The reduction tree above this step was written by others: `Green14.W_3_15.R1.H2.R1.H2.R2`
  (split at 107 and 105) by @SGT-Cho, following the four-case split of PR 17025 by @Genbox.
- The verifier used in every proof file here (bit-packed search state, `choose`, `erase`,
  `inspect`, gates, `verifyWith` and its soundness proof, `force122`, `endpoint_blocked_blue`)
  is copied UNCHANGED from the merged proof of `Green14.W_3_15.R1.H2.R1.H2.R2.H2` by @Genbox
  (PR 37885). None of that Lean code is ours.
- The Python tooling that produced the certificates (a port of that verifier, a DPLL-style
  search and an emitter) was written by another worker of this fleet for owner @cole-dexter and
  handed over on branch `fable-fleet/w315-handoff`. This session added the case split, the
  per-case generation and the Lean emission for the new statements, and ran all Lean checks.

## What is original here

The starting state for this case, the search tree and its certificate (90 gates and the
top-level instruction table), and the final theorem that connects the certificate to the
statement. The branching rule: among the progressions with the fewest remaining sites, take the
site that occurs most often in progressions with at most one more remaining site, nearest
to 115.

## Limitations

- The certificate was first validated by the Python port of the verifier, then by the Lean
  kernel through tools/oma.sh check. Only the second is evidence.
- Local check time is long (see the report to the orchestrating session); the merged sibling
  with 123,890 branch points is larger, so this file should fit wherever that one did.

## References

1. T. Ahmed, O. Kullmann, H. Snevily, On the van der Waerden numbers w(2; 3, t),
   Discrete Appl. Math. 174 (2014), 27-51.
