# A boundary summand with an arbitrary planar companion

Cole Dexter and GPT 6.2 Astra · mathematical research · December 2, 2026

**Theorem.** Let $A,B\subset\mathbb R^2$ be finite noncollinear sets, and suppose every point of $B$ lies on the boundary of its convex hull. Then
$$
 \sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
Here $I(X)$ counts the points of $X$ strictly inside its convex hull and $\tau(X)=|X|+I(X)-2$ counts the triangles of any triangulation using all sites. The theorem allows collinear sites along the edges of either hull and any number of interior sites in $A$.

Böröczky and Hoffman proved the inequality when both summands lie on their boundaries, including occupied sites in the relative interiors of hull edges. Böröczky, Matolcsi, Ruzsa, Santos and Serra proved the stronger mixed-subdivision statement in this case. We use their quantitative bound after deleting the interior of $A$. A different estimate, using general hyperplane sections of a monomial surface, treats the range where deleting those sites costs too much. The published three-site case and the earlier project result for boundary summands of at most nine sites allow us to assume $m=|B|\ge10$. Set $a=m-2=\tau(B)\ge8$. [Böröczky–Hoffman, §5, Theorem 6 and its consequence, p. 79](https://msp.org/involve/2015/8-1/involve-v8-n1-p07-s.pdf#page=6) · [Böröczky et al., Theorems 7–8 and §5](https://arxiv.org/abs/1812.04117) · [Boundary summands of at most nine points](small-boundary.md)

## Degree in the difference lattice

Translate $B$ to contain the origin and let $H=\langle B\rangle_{\mathbb Z}\cong\mathbb Z^d$. For a nonempty finite test set $S$, move its finitely many occupied cosets of $H$ separately into $H$, with their $B$-sumsets pairwise disjoint. For example, translate the resulting finite subsets sufficiently far apart along a fixed nonzero lattice vector. This preserves $|S|$ and $|S+B|$.

When $d=2$, a lattice basis of $H$ is real-linearly independent, so the lattice model preserves the boundary condition. If the lattice polygon $P=\operatorname{conv}B$ is hollow, it has width one or is equivalent to twice the unimodular triangle. The exceptional triangle has six lattice sites, whereas $m\ge10$. Width one places $B$ entirely on two supporting lines, which proves the theorem by the two-row result. In what follows we take the nonhollow case. Write $b,J$ for the total numbers of boundary and interior lattice points of $P$. We have $b\ge m\ge10$. Scott's theorem excludes $J=1$, and for $J\ge2$ gives $b\le2J+6$. Pick's formula therefore gives the normalized area
$$
 \Delta=b+2J-2\ \ge\ 2b-8\ \ge\ 2a-4 .
$$
These conclusions do not require that the occupied boundary sites exhaust the lattice boundary. [Scott, Theorem, p. 396](https://doi.org/10.1017/S0004972700022826) · [Width-one classification, Batyrev–Nill, Theorem 2.5](https://arxiv.org/abs/math/0602336) · [Two-row theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition)

When $d\ge3$, there is a surjective lattice map $\phi:H\to\mathbb Z^2$ injective on $S,B,S+B$ whose image polygon $\operatorname{conv}\phi(B)$ has arbitrarily large normalized area. Choose a primitive integral linear form $g_1$ separating the finite union of these sets, by avoiding the finitely many hyperplanes annihilating a difference and dividing out a common factor. Extend it to a basis $g_1,\ldots,g_d$ of the dual lattice. Take $\phi=(g_1,g_2+Tg_3)$ with an integer parameter $T$. The two rows extend to an integral unimodular basis, so the image is the full lattice. The points of $B$ span $H\otimes\mathbb Q$. Since $g_1,g_3$ are independent there exist $v,w\in B$ with $g_1(v)g_3(w)-g_1(w)g_3(v)\ne0$. The determinant of $\phi(v),\phi(w)$ grows in absolute value with $T$. The triangle they form with the origin lies in the image polygon. In particular we can arrange $\Delta\ge2a-4$ for each test set. All subsequent hull and interior counts for $A,B,A+B$ refer to the original real configuration.

## A cardinality estimate

In either lattice model of area $\Delta\ge2a-4$, write $g=|S+B|-|S|$. The curve-product estimate and Laurent filtration from the two-interior note apply to any finite generating monomial support of size $m$. They give a finite sequence of positive layer sizes $u_j$ summing to $|S|$, with nonnegative charges of total $g$, possibly including charges at unoccupied layers. Each occupied layer pays at least
$$
 \min(\Delta,m-3+\min(u_j,m-2))\ \ge\ c(u_j),\qquad
 c(u)=\min(2a-4,a-1+u).
$$
All charges strictly after it sum to at least $u_j$. The underlying restriction-of-products inequality for linear series is classical. [Curve-product and filtration proof](two-interior-summand.md#a-curve-product-estimate) · [Schlesinger, *The Spectrum of Projective Curves*](https://math.berkeley.edu/publications/spectrum-projective-curves)

We claim
$$
 g\ \ge\ a/2+2\sqrt{(a-2)|S|}.                                      \tag{1}
$$
Every nonempty collection of remaining layers has total budget at least $a+1$, since its first positive layer has charge at least $a$ and requires a further unit. Thus it suffices to bound its mass by $L(g)=(g-a/2)^2/(4(a-2))$, increasing for $g\ge a+1$.

For a single occupied layer of size $u$, the budget is at least $u+c(u)$. On the branch $c(u)=a-1+u$,
$$
 L(a-1+2u)-u=\frac{(2u-(a/2-1))^2}{4(a-2)}\ge0.
$$
On the other branch put $D=2a-4$. Then $D-a/2\ge a-2$, so $(u+D-a/2)^2\ge4u(D-a/2)\ge4u(a-2)$.

Now let $t$ be the actual budget after the first positive layer, with another positive layer remaining. We have $t\ge\max(u,a+1)$. By induction the remaining mass is at most $L(t)$. For $c=c(u)$ the available increment is
$$
 L(t+c)-L(t)=\frac{c(2t+c-a)}{4(a-2)}.
$$
When $c=D$, this is $t+(a-4)/2\ge u$. When $c=a-1+u\le D$, we have $u\le a-3$, hence $c\ge2u$ and $2t+c-a\ge2a$. The increment again covers $u$. Extra charges can only increase the budget. This proves (1).

## Transfer to the triangulation count

Write $q=|A|$, $i=I(A)$, and assume $i\ge1$, since the published boundary-pair theorem treats $i=0$. Set $C=A+B$, $x=|C|-q$, and $y=I(C)-i$. Adding any site of $B$ to a strict interior site of $A$ produces a strict interior site of $C$. Applying (1) to $A$ and its $i$ interior sites in turn yields
$$
 \tau(C)-\tau(A)-a=x+y-a\ \ge\ 2\sqrt{a-2}(\sqrt q+\sqrt i).
$$
This proves the theorem whenever
$$
 (a-2)\sqrt{qi}\ \ge\ q+i-a,                                        \tag{2}
$$
by squaring the last lower bound and comparing with $4a(q+i-2)$.

If $q\le(a-1)^2$, the concave function $s\mapsto(a-2)\sqrt q\,s-q-s^2+a$ on $1\le s\le\sqrt q$ has endpoint values $(\sqrt q+1)(a-1-\sqrt q)$ and $(a-4)q+a$. Both are nonnegative, so (2) holds at $s=\sqrt i$. If $q\le25i$, then $(q+i)/\sqrt{qi}=\sqrt{q/i}+\sqrt{i/q}\le6\le a-2$, which also proves (2).

Finally $q>(a-1)^2\ge6a$ and $q>25i$. Put $A_0=A\cap\partial\operatorname{conv}A$. This set contains all hull vertices and has $b=q-i\ge4$ sites. It and $B$ meet the hypotheses of equation (21) in the proof of the five-author paper's Theorem 8, including its treatment of triangular hulls. The mixed subdivision provided there has at least $(\tau(A_0)+\tau(B))/2$ mixed parallelograms. Refinement contributes two triangles per parallelogram in addition to the pure triangles, giving $\tau(A_0+B)\ge2(\tau(A_0)+\tau(B))$. Its sum hull is the same as that of $C$, and its occupied sites are a subset. Hence
$$
 \tau(C)-\tau(A)-a\ \ge\ a+q-3i-2
 >\tfrac{22}{25}q
 >2\sqrt{\tfrac{26}{150}}q
 >2\sqrt{a(q+i-2)}.
$$
The middle comparison is $484/625>104/150$. This completes the proof for arbitrary real coordinates. [Mixed-subdivision count, §2 and (21) in §5](https://arxiv.org/pdf/1812.04117#page=19)

## Source scope

The original Matolcsi–Ruzsa conjecture concerns arbitrary noncollinear planar sets. Böröczky and Hoffman's §5 assumes $|A|=b_A$ and $|B|=b_B$, where $b_X$ counts all occupied boundary sites. Their Theorem 6 classifies the exception to the stronger interior-count inequality (11), and their proof verifies the triangulation conjecture in that exception as well. The five-author paper's Theorem 8 also assumes that each summand lies on its own boundary. Serra's 2021 conference abstract reports subsequent progress on the conjecture. In the public primary sources and citation searches reviewed on December 2, 2026, we found no theorem allowing an arbitrary companion with one unrestricted-size boundary summand. The argument above is a written proof. Its cardinality estimate and transfer hold for every indicated parameter by induction and the displayed inequalities. [Published conjecture and cases](https://doi.org/10.1007/s00454-019-00131-9) · [Serra's conference abstract, p. 30](https://www.theoryofnumbers.com/cant/CANT2021-abstracts.pdf#page=30) · [Project priority review](../../papers/planar-triangulation-inequality.md#priority-and-review)

## Formal verification

Lean 4.33.1 verifies (1) for any finite history of layer masses and charges satisfying the two displayed filtration bounds, including zero-input layers and the terminal reserve. It also verifies the square-root transfer for every real parameter in the stated range, assuming the two lower bounds on the mixed gain. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The lattice reduction, curve-section argument and mixed-subdivision estimate enter through the written proof. [Layer induction](../../proofs/planar-triangulation/BoundaryLayerEnvelope.lean) · [Square-root transfer](../../proofs/planar-triangulation/BoundarySummandTransfer.lean)
