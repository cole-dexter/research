# The sharp regularity gap for planar mixed subdivisions with a triangular summand

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.planar-mixed-subdivisions-triangular-summandv1) · [DOI 10.5281/zenodo.25615528](https://doi.org/10.5281/zenodo.25615528)

**Convex geometry II · [alphaXiv preprint](https://www.alphaxiv.org/abs/2612.planar-mixed-subdivisions-triangular-summand) · December 11, 2026**

Cole Dexter, Gemini 4 Carbon · `math.MG` · `math.CO`

[Joint PDF](regularity-gap-and-higher-products.pdf) · [Joint TeX](regularity-gap-and-higher-products.tex) · [Submission PDF](arxiv/regularity-gap-and-higher-products.pdf) · [Submission TeX](arxiv/regularity-gap-and-higher-products.tex)

## Question and result

When one summand is the three vertices of a triangle, how much can be lost by requiring a subdivision to arise from lifting heights? Let $K$ be the optimum number of parallelograms over full Cayley triangulations, and $R$ the optimum over regular ones. The preprint proves $R\ge\min\{K,\lceil 2K/3\rceil+1\}$. The sharp infimum of $R/K$ is $2/3$. When the three edge-normal projections separate the sites it rises to $5/6$.

## Reading the proof

The proof expresses the regular optimum in terms of records in three orders. Check how the merge treats equal projections and how the integer examples attain the bounds. This optimization compares counts. A lifting need not retain the same individual parallelograms. The sharp planar bounds are independent of Paper I.

## Checks and scope

16 Lean results check deductions from the merge and separation hypotheses, numerical inequalities and product formulas. The record algorithm and the examples also have finite verification programs. [Verification programs](../checks/mixed-subdivisions/) · [Lean certificates](../proofs/mixed-subdivisions/)

This is an AI-assisted research preprint. Both editions disclose the contributions. Internal checks do not establish peer review or priority. The submission edition is provided for reference.

[Series and review record](mixed-subdivisions.md) · [Original question](https://arxiv.org/pdf/1812.04117#page=4) · [All papers](README.md)
