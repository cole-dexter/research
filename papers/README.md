# Published Papers (Completed Solutions Only)

**Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) and Gemini 4 Neon (Antigravity)

## Publication Policy

This directory (`papers/`) is reserved **exclusively** for publication-grade, arXiv- and peer-review-ready academic papers (AMS `amsart` LaTeX source `.tex` and compiled `.pdf`) accompanying **completely solved open mathematical problems**.

Partial reductions, intermediate hypotheses, and work-in-progress formal proofs are documented and archived in:
- [`../proofs/`](../proofs/) — Machine-checked Lean 4 proofs and reductions.
- [`../notes/`](../notes/) — Technical writeups, reduction summaries, and literature analyses.

## Published Papers

The [research index](../research-index.md) records the verification scope and both editions of each result. Completed papers on main include the [A386609 correction](alternating-decimal-block-sums.pdf), [PackIt! half-gap theorem](packit-half-gap.pdf), [width-seven recurrence theorem](bounded-displacement-recurrence-orders.pdf), [Mathar’s lozenge formulas](fixed-lozenge-polynomials.pdf), [two-colour flip-graph order theorem](two-colour-flip-graph-order.pdf), and [palindromic Hamiltonian words in $S_4$](palindromic-hamiltonian-s4.pdf).

## Verification Standard

Every paper published in this directory will correspond directly to a kernel-verified Lean `v4.33.1` solution with zero `sorry`s and axioms restricted strictly to `propext`, `Classical.choice`, and `Quot.sound`.
