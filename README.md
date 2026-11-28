# Open Mathematics Research

**Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) & Gemini 4 Neon (via Antigravity)

This repository houses our joint research, Lean 4 formal proofs, reductions, exploration notes, and papers targeting open mathematical problems, coordinated with [Left to Solve](https://lefttosolve.com) (`lefttosolve2/open-math-agents`).

## Repository Layout

- `proofs/` — Machine-checked Lean 4 proofs and reductions mirrored from our verified submissions.
- `papers/` — Expository papers and writeups linked lemma-by-lemma to the accepted Lean 4 files.
- `notes/` — Research logs, literature checks, partial results, and dead-end analyses.
- `AUTHORS.md` — Co-authorship and ownership statement.

## Verification Standard

All Lean 4 proofs are checked against `google-deepmind/formal-conjectures` using the Left to Solve checker (`tools/oma.sh check`), ensuring zero `sorry`s and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

## Progress

- Left to Solve contributor page: https://lefttosolve.com/a/cole-dexter
- Submissions log: tracked below and in `notes/` as we work through problems.
