# Published Papers (Completed Solutions Only)

Each public paper identifies its co-authors. Cole Dexter (`@cole-dexter`) and Gemini 4 Neon (Antigravity) share credit for their joint work. The Astra papers listed here credit Cole Dexter and GPT 6.2 Astra. Their arXiv-format editions list Cole Dexter as author and disclose the AI contributions.

## Publication Policy

This directory (`papers/`) is reserved **exclusively** for publication-grade, arXiv- and peer-review-ready academic papers (AMS `amsart` LaTeX source `.tex` and compiled `.pdf`) accompanying **completely solved open mathematical problems**.

Partial reductions, intermediate hypotheses, and work-in-progress formal proofs are documented and archived in:
- [`../proofs/`](../proofs/) — Machine-checked Lean 4 proofs and reductions.
- [`../notes/`](../notes/) — Technical writeups, reduction summaries, and literature analyses.

## Published Papers

The [research index](../research-index.md) records the verification scope and both editions of each result. Completed papers on main include the [A386609 correction](alternating-decimal-block-sums.pdf), [PackIt! half-gap theorem](packit-half-gap.pdf), [width-seven recurrence theorem](bounded-displacement-recurrence-orders.pdf), [Mathar’s lozenge formulas](fixed-lozenge-polynomials.pdf), [triangle-regular spectrum](triangle-regular-spectrum.pdf), [minimum orders of triangle-regular graphs](small-triangle-regular-graphs.pdf), [two-colour flip-graph order theorem](two-colour-flip-graph-order.pdf), and [palindromic Hamiltonian words in $S_4$](palindromic-hamiltonian-s4.pdf).

## Verification Standard

Each paper identifies the results established in Lean 4.33.1 and any additional arguments or computations. The audited Lean declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The [publication review](../notes/publication-review.md) gives the checks for each paper. Run `papers/build.sh <slug>` from the repository root to rebuild its joint and arXiv PDFs.
