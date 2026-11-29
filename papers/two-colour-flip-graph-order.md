# The minimum order of two-colour flip graphs

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Joint edition PDF](two-colour-flip-graph-order.pdf) · [LaTeX source](two-colour-flip-graph-order.tex) · [arXiv-format PDF](arxiv/two-colour-flip-graph-order.pdf) · [arXiv-format LaTeX source](arxiv/two-colour-flip-graph-order.tex)

A two-colour flip graph has blue degree $b$ and red degree $r>b$ at every vertex, but every closed neighbourhood induces more blue edges than red edges. Caro, Lauri, Mifsud, Yuster and Zarb characterized the possible pairs and asked about the smallest order $h(b,r)$. Mifsud later asked when $h(b,r)$ grows only linearly in $b+r$. [Original problem](https://doi.org/10.1007/s00373-024-02838-w) · [Follow-up question](https://arxiv.org/abs/2401.02315)

We determine the order of magnitude of $h$ over the entire admissible range. Write $s=b+1$ and $\delta=\binom{s}{2}-1-r$. Then
$$
\frac{rs^2}{s+2\delta}\;\le\;h(b,r)\;\le\;48\frac{rs^2}{s+2\delta}.
$$

It follows that $h(b,r)=\Theta(b+r)$ on a family with $b\to\infty$ exactly when $\delta=\Omega(b^2)$ on that family. If $\delta=o(b^2)$ then $h(b,r)/(b+r)\to\infty$. If $\delta=o(b)$ then $h(b,r)\sim r(b+1)$.

At the largest possible red degree, where $\delta=0$, the answer is exact. There are $(b+1)(r+1)$ vertices. Every minimizer consists of $r+1$ complete blue graphs on $b+1$ vertices, with one perfect red matching between each pair, subject to the absence of an all-red triangle. The unrestricted exact value of $h$ at interior degree pairs remains open.

The proof counts triangles to bound the overlap of the closed blue neighbourhoods of a vertex's red neighbours. The upper bound combines blue multipartite graphs with a red regular bipartite graph. At zero slack the triangle count forces the additional structure needed for the exact result. [Lean proof](../proofs/FlipGraphOrder.lean) · [Verified growth criterion](../proofs/flip-graph-order/FlipGrowth.lean) · [Reproduction instructions](../notes/FlipGraphOrder.md)
