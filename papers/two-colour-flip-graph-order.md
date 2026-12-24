# The minimum order of two-colour flip graphs

[alphaXiv v1](https://www.alphaxiv.org/abs/2611.two-colour-flip-graphs-minimum-orderv1) · [DOI 10.5281/zenodo.25615499](https://doi.org/10.5281/zenodo.25615499)

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Joint edition PDF](two-colour-flip-graph-order.pdf) · [LaTeX source](two-colour-flip-graph-order.tex) · [arXiv-format PDF](arxiv/two-colour-flip-graph-order.pdf) · [arXiv-format LaTeX source](arxiv/two-colour-flip-graph-order.tex)

A two-colour flip graph has blue degree $b$ and red degree $r>b$ at every vertex, but every closed neighbourhood induces more blue edges than red edges. Caro, Lauri, Mifsud, Yuster and Zarb characterized the possible pairs and asked about the smallest order $h(b,r)$. Mifsud later asked when $h(b,r)$ grows only linearly in $b+r$. [Original problem](https://doi.org/10.1007/s00373-024-02838-w) · [Follow-up question](https://arxiv.org/abs/2401.02315)

We determine the order of magnitude of $h$ over the entire admissible range. Write $s=b+1$ and $\delta=\binom{s}{2}-1-r$. Then
$$
\frac{rs^2}{s+2\delta}\;\le\;h(b,r)\;\le\;48\frac{rs^2}{s+2\delta}.
$$

It follows that $h(b,r)=\Theta(b+r)$ on a family with $b\to\infty$ exactly when $\delta=\Omega(b^2)$ on that family. If $\delta=o(b^2)$ then $h(b,r)/(b+r)\to\infty$. If $\delta=o(b)$ then $h(b,r)\sim r(b+1)$.

At the largest possible red degree, where $\delta=0$, the answer is exact. There are $(b+1)(r+1)$ vertices. Every minimizer consists of $r+1$ complete blue graphs on $b+1$ vertices, with one perfect red matching between each pair, subject to the absence of an all-red triangle. At the first interior pair we obtain $h(3,4)=14$. Both previous papers gave a 16-vertex graph as the smallest known. In a $(3,4)$-flip graph, the closed blue stars of a vertex's four red neighbours miss the vertex itself. Their overlaps imply at least 13 vertices, and the cubic blue graph forces the order to be even. The dihedral group of order 14 attains the bound. Its rotation $a$ and reflection $u$ give blue generators $u,a,a^{-1}$ and red generators $au,a^2,a^4u,a^{-2}$. Every closed neighbourhood contains seven blue and six red edges. The exact value for general interior pairs remains open. [Previous construction](https://doi.org/10.1007/s00373-024-02838-w) · [Fourteen-vertex construction](../proofs/flip-graph-order/FlipFourteen.lean)

The proof counts triangles to bound the overlap of the closed blue neighbourhoods of a vertex's red neighbours. The upper bound combines blue multipartite graphs with a red regular bipartite graph. At zero slack the triangle count forces the additional structure needed for the exact result. [Lean proof](../proofs/FlipGraphOrder.lean) · [Verified growth criterion](../proofs/flip-graph-order/FlipGrowth.lean) · [Reproduction instructions](../notes/FlipGraphOrder.md)
