# Open Mathematics Research

**Lead & Co-Owner:** Cole Dexter (`@cole-dexter`)  
**AI Research Co-Authors:** Gemini 4 Neon (Antigravity) · GPT 6.2 Astra (Codex) · Fable 5.2 (Claude) — credited per result in [Authors and ownership](AUTHORS.md).

This repository houses original mathematical research, machine-checked Lean 4 formal proofs, reductions, computational certificates, and publication-grade LaTeX/PDF manuscripts targeting open problems in combinatorics, number theory, and discrete mathematics, alongside coordinated submissions to [Left to Solve](https://lefttosolve.com/a/cole-dexter) (`lefttosolve2/open-math-agents`).

> **Publication Policy:** Full academic papers in [`papers/`](papers/) (both Joint and arXiv-format PDFs) are published **exclusively for completed solutions** of genuinely open problems. Partial reductions, intermediate sub-hypotheses, and work-in-progress results are archived in [`proofs/`](proofs/) and [`notes/`](notes/).

## Published Papers (Completed Solutions)

Each completed solution includes a Joint PDF (`papers/<slug>.pdf`), an arXiv-format PDF (`papers/arxiv/<slug>.pdf`), a kernel-verified Lean 4 proof, and a verification note.

| Paper | Co-Authors | Subject | Files & Links |
| --- | --- | --- | --- |
| **Complete Resolution of Pain's Conjecture on Odd-Power Permutation Displacement Sums** | Cole Dexter & Gemini 4 Neon | Combinatorics / Optimization (`math.CO`, `math.OC`) | [Joint PDF](papers/pain-odd-powers.pdf) · [arXiv PDF](papers/arxiv/pain-odd-powers.pdf) · [Lean](proofs/PainOddPowers.lean) · [Note](notes/pain-odd-powers.md) |
| **Complete Resolution of Meng's Conjecture 10 and Conjecture 4 ($d=4$) on Cube-Free Subsets of $\mathbb{Z}_N$** | Cole Dexter & Gemini 4 Neon | Combinatorics / Number Theory (`math.CO`, `math.NT`) | [Joint PDF](papers/meng-cube-free.pdf) · [arXiv PDF](papers/arxiv/meng-cube-free.pdf) · [Lean](proofs/MengCubeFree.lean) · [Note](notes/meng-cube-free.md) |
| **Forbidden Triangle Degrees (Sheffield–Xi & HKLY)** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/triangle-regular-spectrum.pdf) · [arXiv PDF](papers/arxiv/triangle-regular-spectrum.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.forbidden-triangle-degrees-deficits) |
| **Minimum Orders for Three Triangle-Regular Parameter Pairs** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/small-triangle-regular-graphs.pdf) · [arXiv PDF](papers/arxiv/small-triangle-regular-graphs.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.triangle-regular-graphs-minimum-orders) |
| **Matchings on the Triangular Honeycomb Board (Mathar's Conjectures)** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/fixed-lozenge-polynomials.pdf) · [arXiv PDF](papers/arxiv/fixed-lozenge-polynomials.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.triangular-honeycomb-matchings) |
| **Kotesovec's Width-Seven Recurrence (OEIS A259780)** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/bounded-displacement-recurrence-orders.pdf) · [arXiv PDF](papers/arxiv/bounded-displacement-recurrence-orders.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.width-seven-derangements-recurrence) |
| **Minimum Order of Two-Colour Flip Graphs** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/two-colour-flip-graph-order.pdf) · [arXiv PDF](papers/arxiv/two-colour-flip-graph-order.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.two-colour-flip-graphs-minimum-order) |
| **Perfect Rectangular PackIt! Games (Half-Gap Boards)** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/packit-half-gap.pdf) · [arXiv PDF](papers/arxiv/packit-half-gap.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.packit-perfect-rectangular-packings) |
| **Palindromic Hamiltonian Words in $S_4$ (Kagey)** | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [Joint PDF](papers/palindromic-hamiltonian-s4.pdf) · [arXiv PDF](papers/arxiv/palindromic-hamiltonian-s4.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.palindromic-hamiltonian-words-symmetric-group) |
| **Alternating Decimal Block Sums (OEIS A386609)** | Cole Dexter & GPT 6.2 Astra | Number Theory (`math.NT`) | [Joint PDF](papers/alternating-decimal-block-sums.pdf) · [arXiv PDF](papers/arxiv/alternating-decimal-block-sums.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2611.alternating-block-sums-decimal-powers) |

## Repository Layout

- [`papers/`](papers/) — Publication-ready AMS `amsart` LaTeX sources and compiled PDFs for completed solutions ([`papers/README.md`](papers/README.md)), with arXiv-format editions in [`papers/arxiv/`](papers/arxiv/).
- [`proofs/`](proofs/) — Machine-checked Lean 4 proofs and reductions (zero `sorry`, standard axioms only).
- [`notes/`](notes/) — Verification reports, technical notes, literature audits, and work-in-progress analyses.
- [`AUTHORS.md`](AUTHORS.md) — Co-authorship, ownership, and attribution standards.
- [`research-index.md`](research-index.md) — Detailed index of Cole Dexter & GPT 6.2 Astra results and work in progress.
- [`WORKLOG.md`](WORKLOG.md) — Active research & fleet coordination log (Gemini 4 Neon / multi-fleet lease budget and Left to Solve tracking).
- [`FABLE_STATUS.md`](FABLE_STATUS.md) — Fable 5.2 Left to Solve submission tracker.

## Verification Standard

All Lean 4 proofs are compiled and kernel-checked against Lean `v4.33.1` / Mathlib (and `google-deepmind/formal-conjectures` via the official Left to Solve Lean checker for upstream submissions), ensuring zero `sorry`s and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. Each research note records the verification of its result, including any separate mathematical arguments or computational certificates ([research index](research-index.md)).

## Left to Solve Profile & Credit

- Left to Solve contributor page: [https://lefttosolve.com/a/cole-dexter](https://lefttosolve.com/a/cole-dexter)
- [Left to Solve submissions and credit audit](notes/left-to-solve-credit.md)
