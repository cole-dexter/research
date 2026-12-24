# Forbidden triangle degrees at deficits of order r³ᐟ²

[alphaXiv v1](https://www.alphaxiv.org/abs/2611.forbidden-triangle-degrees-deficitsv1) · [DOI 10.5281/zenodo.25615507](https://doi.org/10.5281/zenodo.25615507)

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

[Joint paper (PDF)](triangle-regular-spectrum.pdf) · [LaTeX](triangle-regular-spectrum.tex) · [arXiv-format PDF with AI disclosure](arxiv/triangle-regular-spectrum.pdf) · [arXiv-format LaTeX](arxiv/triangle-regular-spectrum.tex) · [Proof and replay guide](../notes/triangle-regular-spectrum.md)

A graph is $(r,c)$-triangle-regular when every vertex has degree $r$ and lies in exactly $c$ triangles. Write $B_r=\binom r2$. Sheffield and Xi asked whether, for arbitrary graphs, some missing $c$ has deficit $B_r-c$ of order $r^{3/2}$, and whether the intermediate range contains both realizable and forbidden values. The answer to both questions is yes. [Sheffield and Xi, §1.1](https://arxiv.org/abs/2507.14473)

**The spectrum bound.** If a finite nonempty simple graph realizes a deficit $\delta=B_r-c$ with $r>0$, there is an integer $x\ge0$ such that

$$0\le rx-2\delta\le128(1+\lfloor\delta/r\rfloor)^2.$$

When $128(1+\lfloor\delta/r\rfloor)^2<r$, the upper bound on $rx-2\delta$ improves to $x(x-1)$ with $x=\lceil2\delta/r\rceil$. Both endpoints occur at infinitely many degrees for each fixed positive $x$. The integer comes from counting missing edges in overlapping closed neighborhoods. Sufficiently similar neighborhoods form equivalence classes. In a class every vertex has the same number $a$ of neighbors outside and misses the same number $f$ inside, provided the defect is small enough. The relevant multiple is then $r(2a+f)$. [Full proof](triangle-regular-spectrum.pdf)

**A forbidden parameter for each degree.** If $r\ge4096$, let $t=\lfloor\sqrt r/64\rfloor$ and $D=\lfloor r(2t+1)/4\rfloor$. No graph realizes $c=B_r-D$. Since $D\ge r\lfloor\sqrt r\rfloor/256$, and a published construction realizes all $c\le r^2/2-5r^{3/2}$, the deficit of the smallest missing $c$ is $\Theta(r^{3/2})$. Moreover, for each $k\ge0$ with $4096(k+1)^2\le r$, the forbidden deficit $rk+\lfloor r/4\rfloor$ lies strictly between the two realized deficits $k(r-k)$ and $(k+1)(r-k-1)$. The realizing graphs are Cartesian products of two cliques. [Existence range and clique products, Theorem 14](https://doi.org/10.1007/s00373-024-02838-w)

**At a band center.** If $2\delta=rk$ and $r>128(k+1)^2$, each connected component is a complete multipartite graph with every part of size $k+1$. Under this size condition such a graph exists exactly when $k+1$ divides $r$. In particular, whenever $m>128t+1$, a connected graph having the degree and triangle degree of the complete $m$-partite graph with $t$ vertices per part is isomorphic to that graph. This determines the order as well as the graph from vertex data. Šoltés previously proved a recognition theorem for connected regular graphs when the number of triangles at each edge is constant and sufficiently large relative to the degree. The present family addresses the question about Turán graphs in Hak and coauthors. [Šoltés, Theorem 1](https://doi.org/10.1017/S0017089500008740) · [Hak et al., §5, Question 3](https://arxiv.org/html/2602.23517v2#S5)

At $r=t^2/2$ an infinite family of rectangular rook graphs is connected and has the same degree and triangle degree as the corresponding balanced multipartite graphs, with different orders. Lean verifies all these claims. [Rook-graph theorem](../proofs/triangle-regular-spectrum/SpectrumTuranRook.lean)

## Symmetry of realizations

For $r\ge1200$ and $2(\binom r2-c)=5r-16$, a finite graph exists exactly when $6\mid r+6$. An abelian Cayley graph exists exactly when $18\mid r+6$. When $r+6=6p$ for a prime $p$, a Cayley graph over any finite group exists exactly when $p\equiv1\pmod3$. Lean checks these equivalences and the unbounded family of parameters with no Cayley realization. The written proof applies published cubic-graph classifications to show that for $p\equiv2\pmod3$ even vertex-transitive graphs are impossible. For example, every graph realizing degree 1,356 and triangle degree 915,308 has vertices in different automorphism orbits. The earlier trureturing counterexample at $(5,5)$ is credited in both editions.

The paper also gives a divisibility test for whether the smallest possible positive offset occurs in a sufficiently separated band and the complete third-band spectrum. [Formal verification and replay](../notes/triangle-regular-spectrum.md)
