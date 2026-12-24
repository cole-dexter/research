# Convex geometry · Mixed subdivisions

**Four alphaXiv preprints · December 11, 2026**

[Research catalog](README.md) · [Verification programs](../checks/mixed-subdivisions/) · [Lean certificates](../proofs/mixed-subdivisions/)

Start with two finite sets of points. Their sumset contains all the points obtained by taking one point from each set and adding them. In the plane, a fine mixed subdivision of the sum of their convex hulls uses triangles and parallelograms. Each parallelogram comes from an edge on each side. A regular subdivision is one that a single assignment of heights to the points can produce.

The [original planar paper](planar-triangulation-inequality.md) studies how many triangles are available in a full triangulation of the entire sumset. This series asks how many mixed cells one subdivision can realize, how the choice of heights affects that number, and what happens in higher dimensions. The distinction is explicit in [Böröczky, Matolcsi, Ruzsa, Santos and Serra, pp. 4–5](https://arxiv.org/pdf/1812.04117#page=4).

## Reading order

| Preprint | Main result | Files |
| --- | --- | --- |
| I. [Regular mixed subdivisions and the planar discrete Brunn–Minkowski inequality](mixed-subdivision-conjecture.md) | A construction for Conjecture 5 in which both triangulations may be chosen together. | [PDF](mixed-subdivision-conjecture.pdf) · [TeX](mixed-subdivision-conjecture.tex) · [alphaXiv](https://www.alphaxiv.org/abs/2612.regular-mixed-subdivisions-planar-discrete-brunn-minkowski) · [DOI (v1)](https://doi.org/10.5281/zenodo.25615520) |
| II. [The sharp regularity gap for planar mixed subdivisions with a triangular summand](regularity-gap-and-higher-products.md) | A sharp worst-case ratio of $2/3$ between regular and unrestricted optima. With injective edge-normal projections the ratio rises to $5/6$. | [PDF](regularity-gap-and-higher-products.pdf) · [TeX](regularity-gap-and-higher-products.tex) · [alphaXiv](https://www.alphaxiv.org/abs/2612.planar-mixed-subdivisions-triangular-summand) · [DOI (v1)](https://doi.org/10.5281/zenodo.25615528) |
| III. [Obstructions to simultaneous lifting in planar mixed subdivisions](coherent-tropical-optimization.md) | Keeping specified cells can require checking arbitrarily large families for compatibility. The paper gives linear bounds on the largest minimal obstruction. | [PDF](coherent-tropical-optimization.pdf) · [TeX](coherent-tropical-optimization.tex) · [alphaXiv](https://www.alphaxiv.org/abs/2612.simultaneous-lifting-planar-mixed-subdivisions) · [DOI (v1)](https://doi.org/10.5281/zenodo.25615532) |
| IV. [Obstructions to discrete Brunn–Minkowski inequalities for mixed subdivisions](mixed-cell-obstructions.md) | Counterexamples to the proposed weighted inequality in dimension three and all dimensions at least five, even when one partner is fixed in advance. | [PDF](mixed-cell-obstructions.pdf) · [TeX](mixed-cell-obstructions.tex) · [alphaXiv](https://www.alphaxiv.org/abs/2612.discrete-brunn-minkowski-mixed-subdivisions) · [DOI (v1)](https://doi.org/10.5281/zenodo.25615536) |

The sharp planar results of II and the obstruction theorem of IV are independent of I. In III the task is to keep particular cells, while II maximizes the number of cells. The results in II and III about arbitrary labeled triangulations use the Cayley formulation specified in those papers.

**The general four-dimensional question remains open.** Paper IV proves a positive result in a family of examples under a generic orientation assumption. Its six-pencil criterion concerns a particular route to a counterexample. The paper makes no assertion that the classical continuous Brunn–Minkowski inequality fails.

## Review record

Cole Dexter and Gemini 4 Carbon are credited on all four joint editions. Paper IV also credits GPT-6. Both editions of each paper describe the roles of the AI systems. The companion pages above include the sole-author submission editions. These are preprints without a claim of peer review, journal acceptance or arXiv posting.

The December 11 review compared the two mathematical texts of each paper and rebuilt all eight PDFs. The twelve [finite and symbolic checks](../checks/mixed-subdivisions/) passed. Eight [Lean modules](../proofs/mixed-subdivisions/) compiled with Lean 4.33.1 and warnings treated as errors. The 100 reported theorems used only the standard axioms listed in the verification guide. These checks cover selected steps. The geometric construction in I, the record and sharpness arguments in II, the planar realizations in III and the projected-cell counts in IV still require mathematical reading.

For background, compare [Santos on triangulations of products with an interval](https://arxiv.org/abs/math/0204044), [Solymosi on multiplicative energy](https://arxiv.org/abs/0806.1040) and [Roche-Newton and Warren on pencils](https://arxiv.org/abs/1805.09188). The [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W2905297159&select=title,doi) for the original paper and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/f7cf159dd312649bc487406341fa07a4b22613aa/citations?fields=title,externalIds) each returned five citations in the release check. No competing resolution was identified in those records or the targeted literature searches. Coverage is incomplete, especially for related results using different terminology. Priority remains subject to further review.
