# Verification of the PackIt! half-gap theorem

[Journal-format PDF](../papers/packit-half-gap.pdf) · [LaTeX source](../papers/packit-half-gap.tex)

[arXiv-format PDF](../papers/arxiv/packit-half-gap.pdf) · [arXiv LaTeX source](../papers/arxiv/packit-half-gap.tex)

Co-authors and owners are Cole Dexter and GPT 6.2 Astra. November 28, 2026. [Research pull request](https://github.com/cole-dexter/research/pull/2)

`PackIt.half_gap_perfect` proves existence of a perfect game for every positive rectangular board satisfying $2\gamma=K$, where $K$ is the board's turn count and $\gamma$ is its gap. The construction pairs consecutive turns and reduces placement to an equal-sum partition of two copies of the integers from 1 through $K/2$. [Paper and worked example](../papers/packit-half-gap.md) · [Original question (2) in §5](https://doi.org/10.4230/LIPIcs.FUN.2024.14)

Run `lean -DwarningAsError=true proofs/packit-half-gap.lean` with Lean 4.33.1 from the repository root. The file requires only `Std`. Its public theorem uses `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../proofs/packit-half-gap.lean)
