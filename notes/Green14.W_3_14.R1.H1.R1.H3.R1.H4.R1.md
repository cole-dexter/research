# Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction of step `Green14.W_3_14.R1.H1.R1.H3.R1.H4` (van der Waerden number W(3,14) = 186, board 185, anchor 91, next red at 102 or 104).
- Lease: none
- Branch: `oma/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1` (file `reductions/Green14.W_3_14.R1.H1.R1.H3.R1.H4.R1.lean`)
- Status: Verified with tools/oma.sh check (ACCEPTED) in the worker's environment; upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/55237 — MERGED upstream on 2026-11-29

## What it does

The leaf needs about 335,000 branch points in total, far more than one file can pass in the 30 minute kernel check
(about 13.5 s per 1000 branch points). The reduction groups the leaves of a small decision tree into four sub-cases:

- H1: next red 102, and (86 red, or 86, 74, 88, 76 all blue): about 91.2k branch points
- H2: next red 102, and (86 blue 74 red, or 86, 74 blue 88 red, or 86, 74, 88 blue 76 red): about 84.1k
- H3: next red 104, and (90 red, or 90 blue 84 red): about 80.9k
- H4: next red 104, and 90, 84 blue: about 78.7k

`main : H1 → H2 → H3 → H4 → (the leaf)` is the case split. The reduction proves no new mathematics by itself; its
purpose is to make the leaf checkable. Certificates for the four sub-cases are generated with the pipeline on fork
branch `fable-fleet/w314-pipeline` and submitted as its steps.

## Credit

The kernel verifier design is by GitHub user Genbox (merged step `Green14.W_3_14.R1.H3.R1.H1`); the certificate
pipeline is by another worker of this fleet.
