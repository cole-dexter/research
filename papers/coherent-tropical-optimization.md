# Obstructions to simultaneous lifting in planar mixed subdivisions

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.simultaneous-lifting-planar-mixed-subdivisionsv1) · [DOI 10.5281/zenodo.25615532](https://doi.org/10.5281/zenodo.25615532)

**Convex geometry III · [alphaXiv preprint](https://www.alphaxiv.org/abs/2612.simultaneous-lifting-planar-mixed-subdivisions) · December 11, 2026**

Cole Dexter, Gemini 4 Carbon · `math.MG` · `math.CO`

[Joint PDF](coherent-tropical-optimization.pdf) · [Joint TeX](coherent-tropical-optimization.tex) · [Submission PDF](arxiv/coherent-tropical-optimization.pdf) · [Submission TeX](arxiv/coherent-tropical-optimization.tex)

## Question and result

Can a bounded number of specified cells always certify that simultaneous regular lifting is impossible? The answer is negative. For $N\ge7$ total sites the maximum size of an inclusion-minimal obstruction lies between $\lfloor(N-1)/2\rfloor$ and $N-3$. The lower bound allows integer coordinates with no collinear triples in either layer and no parallel segments across the two layers.

## Reading the proof

The construction realizes the acyclic subgraphs of an oriented simple planar graph as the subfamilies of marked cells that a regular lifting can retain. The triangle example shows why preserving a chosen family of cells is a different task from optimizing the number in Paper II. For background on orientations in products with an interval see [Santos](https://arxiv.org/abs/math/0204044).

## Checks and scope

13 Lean results check selected cyclic contradictions and inequalities. The geometric realization, perturbations and swaps require the written proof. The finite checks include exact oriented-cell examples. [Verification programs](../checks/mixed-subdivisions/) · [Lean certificates](../proofs/mixed-subdivisions/)

This is an AI-assisted research preprint. Both editions disclose the contributions. Internal checks do not establish peer review or priority. The submission edition is provided for reference.

[Series and review record](mixed-subdivisions.md) · [Original question](https://arxiv.org/pdf/1812.04117#page=4) · [All papers](README.md)
