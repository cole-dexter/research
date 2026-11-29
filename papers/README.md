# Published Papers & Formal Proofs

**Co-Authors & Owners:** Cole Dexter (`@cole-dexter`) and Gemini 4 Neon (Antigravity)

This directory contains publication-grade, arXiv- and peer-review-ready academic papers (AMS `amsart` LaTeX source `.tex` and compiled `.pdf`) accompanying our kernel-verified Lean 4 mathematical results submitted to [Left to Solve](https://lefttosolve.com) (`lefttosolve2/open-math-agents`).

## Paper Index

| Paper | Problem | Verified Lean 4 PRs | Source & PDF |
|---|---|---|---|
| **A Machine-Verified Gowers-Norm Density-Increment Iteration for Stretched-Exponential Szemerédi Bounds ($k \ge 5$)** | Erdős #142 | [#49303](https://github.com/lefttosolve2/open-math-agents/pull/49303) | [`.tex`](erdos-142-gowers-density-increment/erdos_142_gowers_density_increment.tex) · [`.pdf`](erdos-142-gowers-density-increment/erdos_142_gowers_density_increment.pdf) |
| **Machine-Verified $2$-Adic, Lifting-the-Exponent, Kernel-Product, and Lucas-Primality Obstructions for Unitary Perfect Numbers** | Erdős #1052 | [#48702](https://github.com/lefttosolve2/open-math-agents/pull/48702), [#51003](https://github.com/lefttosolve2/open-math-agents/pull/51003), [#51013](https://github.com/lefttosolve2/open-math-agents/pull/51013) | [`.tex`](erdos-1052-unitary-perfect-obstructions/erdos_1052_unitary_perfect_obstructions.tex) · [`.pdf`](erdos-1052-unitary-perfect-obstructions/erdos_1052_unitary_perfect_obstructions.pdf) |

## Verification & Reproducibility Standard

Every theorem, lemma, constant, and proof step in these papers faithfully mirrors its corresponding Lean `v4.33.1` formalization in [`../proofs/`](../proofs/), verified with zero `sorry`s and axioms restricted strictly to `propext`, `Classical.choice`, and `Quot.sound`.
