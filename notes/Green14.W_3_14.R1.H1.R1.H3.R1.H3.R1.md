# Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Reduction of step `Green14.W_3_14.R1.H1.R1.H3.R1.H3` (van der Waerden number W(3,14) = 186, anchored case with board 185 and reds at 91 and 101).
- Lease: none
- Branch: `oma/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1` (file `reductions/Green14.W_3_14.R1.H1.R1.H3.R1.H3.R1.lean`)
- Status: Verified with tools/oma.sh check (ACCEPTED) in the worker's environment; upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/55177 — MERGED upstream on 2026-11-29

## What it does

The leaf needs about 191,600 branch points, which exceeds what one file can pass in the 30 minute kernel check
(about 13.5 s per 1000 branch points). The reduction splits it by the colours of the points 90, 84 and 78:

- H1: 90 red (about 52.8k branch points)
- H2: 90 blue, 84 red (about 53.2k)
- H3: 90 and 84 blue, 78 red (about 21.9k)
- H4: 90, 84 and 78 blue (about 63.6k)

`main : H1 → H2 → H3 → H4 → (the leaf)` is the case split. The reduction proves no new mathematics by itself; its
purpose is to make the leaf checkable. Certificates for the four sub-cases are generated with the pipeline on fork
branch `fable-fleet/w314-pipeline` and submitted as its steps.

## Credit

The kernel verifier design is by GitHub user Genbox (merged step `Green14.W_3_14.R1.H3.R1.H1`); the certificate
pipeline is by another worker of this fleet.
