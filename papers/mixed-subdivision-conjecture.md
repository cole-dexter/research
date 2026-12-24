# Regular mixed subdivisions and the planar discrete Brunn–Minkowski inequality

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.regular-mixed-subdivisions-planar-discrete-brunn-minkowskiv1) · [DOI 10.5281/zenodo.25615520](https://doi.org/10.5281/zenodo.25615520)

**Convex geometry I · [alphaXiv preprint](https://www.alphaxiv.org/abs/2612.regular-mixed-subdivisions-planar-discrete-brunn-minkowski) · December 11, 2026**

Cole Dexter, Gemini 4 Carbon · `math.MG` · `math.CO`

[Joint PDF](mixed-subdivision-conjecture.pdf) · [Joint TeX](mixed-subdivision-conjecture.tex) · [Submission PDF](arxiv/mixed-subdivision-conjecture.pdf) · [Submission TeX](arxiv/mixed-subdivision-conjecture.tex)

## Question and result

Conjecture 5 asks for a mixed subdivision with sufficiently many parallelograms. For planar point sets $A,B$ spanning the plane, let $\tau$ count the triangles in a full triangulation. The preprint constructs at least $\lceil\sqrt{\tau(A)\tau(B)}\rceil$ parallelograms using a single choice of lifting heights. The construction chooses both triangulations together. Prescribing them in advance can prevent the conclusion.

## Reading the proof

Compare the outer layers, then follow the transitions between parallel rows in Sections 3–5. The terminal comparison uses the excess retained from the previous row. In checking the proof, distinguish the geometric estimates from the algebraic implications that use them.

## Checks and scope

53 Lean results cover selected steps, including the comparison assuming the row estimates. The geometric construction and the separation of the lifting scales are written arguments. [Verification programs](../checks/mixed-subdivisions/) · [Lean certificates](../proofs/mixed-subdivisions/)

This is an AI-assisted research preprint. Both editions disclose the contributions. Internal checks do not establish peer review or priority. The submission edition is provided for reference.

[Series and review record](mixed-subdivisions.md) · [Original question](https://arxiv.org/pdf/1812.04117#page=4) · [All papers](README.md)
