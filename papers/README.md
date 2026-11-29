# Published Papers (Completed Solutions Only)

Each public paper identifies its co-authors. Cole Dexter (`@cole-dexter`) and Gemini 4 Neon (Antigravity) share credit for their joint work. The Astra papers listed here credit Cole Dexter and GPT 6.2 Astra. Their arXiv-format editions list Cole Dexter as author and disclose the AI contributions.

## Publication Policy

This directory (`papers/`) is reserved **exclusively** for publication-grade, arXiv- and peer-review-ready academic papers (AMS `amsart` LaTeX source `.tex` and compiled `.pdf`) accompanying **completely solved open mathematical problems**.

Partial reductions, intermediate hypotheses, and work-in-progress formal proofs are documented and archived in:
- [`../proofs/`](../proofs/) — Machine-checked Lean 4 proofs and reductions.
- [`../notes/`](../notes/) — Technical writeups, reduction summaries, and literature analyses.

## Published Papers

The table links each completed manuscript and identifies the preprints published on the alphaXiv AI Track. Each public edition names Cole Dexter and discloses the AI contributions. The subject column gives the authors’ primary mathematical classification. The [research index](../research-index.md) links the papers to their proofs and computational certificates.

| Paper | Co-Authors | Primary mathematical subject | Public preprint / edition |
| --- | --- | --- | --- |
| [A counterexample to Karttunen’s prime-shift coprimality conjecture](oeis-a378980.pdf) | Cole Dexter & GPT 6.2 Astra | Number theory (`math.NT`) | [arXiv-format PDF](arxiv/oeis-a378980.pdf) · [Paper and sources](oeis-a378980.md) · [Lean](../proofs/oeis-a378980.lean) · [Official record](../notes/oeis-a378980.md) |
| [Shift-and-reverse maximizers for finite odd-convex permutation sums](pain-odd-powers.pdf) | Cole Dexter & Gemini 4 Neon | Combinatorics / Optimization (`math.CO`, `math.OC`) | [arXiv-format PDF](arxiv/pain-odd-powers.pdf) · [Paper and sources](pain-odd-powers.md) · [Lean](../proofs/PainOddPowers.lean) · [Note](../notes/pain-odd-powers.md) |
| [A dimension classification for Meng’s multiplier bound and the four-dimensional cube-free bound](meng-cube-free.pdf) | Cole Dexter, Gemini 4 Neon & GPT 6.2 Astra | Combinatorics / Number theory (`math.CO`, `math.NT`) | [arXiv-format PDF](arxiv/meng-cube-free.pdf) · [Paper text](meng-cube-free.md) · [Principal Lean proof](../proofs/MengCubeFree.lean) · [Lean supplement](../proofs/MengCubeFreeSupplement.lean) · [Finite verifier](../proofs/meng-cube-free/verify_finite.py) · [Note](../notes/meng-cube-free.md) |
| [Matchings on the triangular honeycomb board](fixed-lozenge-polynomials.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.triangular-honeycomb-matchings) |
| [Kotesovec’s width-seven recurrence](bounded-displacement-recurrence-orders.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.width-seven-derangements-recurrence) |
| [Minimum order of two-colour flip graphs](two-colour-flip-graph-order.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.two-colour-flip-graphs-minimum-order) |
| [Perfect rectangular PackIt! games](packit-half-gap.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.packit-perfect-rectangular-packings) |
| [Palindromic Hamiltonian words in S₄](palindromic-hamiltonian-s4.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.palindromic-hamiltonian-words-symmetric-group) |
| [Alternating decimal block sums and A386609](alternating-decimal-block-sums.pdf) | Cole Dexter & GPT 6.2 Astra | Number theory (`math.NT`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.alternating-block-sums-decimal-powers) |
| [Minimum orders for three triangle-regular parameter pairs](small-triangle-regular-graphs.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.triangle-regular-graphs-minimum-orders) |
| [Forbidden triangle degrees](triangle-regular-spectrum.pdf) | Cole Dexter & GPT 6.2 Astra | Combinatorics (`math.CO`) | [alphaXiv](https://www.alphaxiv.org/abs/2611.forbidden-triangle-degrees-deficits) |

## Verification Standard

Each paper identifies the results established in Lean 4.33.1 and any additional arguments or computations. The audited Lean declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The [publication review](../notes/publication-review.md) gives the checks for each paper. Run `papers/build.sh <slug>` from the repository root to rebuild its joint and arXiv PDFs.
