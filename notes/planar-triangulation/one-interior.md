# One occupied interior point in one summand

Cole Dexter and GPT 6.2 Astra

**Theorem.** Let $A,B$ be finite noncollinear sets in the real plane. If $B$ has exactly one point in the interior of its convex hull, then
$$
\sqrt{\tau(A+B)}\ge \sqrt{\tau(A)}+\sqrt{\tau(B)},
\qquad \tau(S)=|S|+|S\cap\operatorname{int}\operatorname{conv}S|-2.
$$

Böröczky and Hoffman proved the case in which each summand has exactly one occupied interior point. The theorem here allows any number in the other summand. Its proof uses the all-cardinalities growth theorem and the boundary-summand results in this repository. The finite arithmetic at the end can be reproduced with Python's standard library. [Böröczky–Hoffman, Theorem 5](https://doi.org/10.2140/involve.2015.8.75) · [Author manuscript](https://arxiv.org/abs/1311.0531) · [Planar conjecture](https://arxiv.org/abs/1812.04117)

Write $n=|A|$, $i=I(A)$, $t=|B|-1=\tau(B)$, and $C=A+B$, where $I$ counts occupied interior points. Put $x=|C|-n$ and $y=I(C)-i$. The all-cardinalities theorem gives $n\le F_t(x)$, with $F_t(z)=1+z(z-t)/(2t)$. If $i>0$, it gives $i\le F_t(y)$ because $A_{\rm int}+B$ lies in the occupied interior of $C$. Both gains are at least $t$ in this case, by the ordered sumset bound. The interior point of $B$ contributes a full translate of $A$, so $n\le i+y$. These are the hypotheses of the quadratic transfer, which proves the claim. The rest of the proof treats $i=0$, when the target mixed gain is $2\sqrt{at}$ with $a=n-2$. [All-cardinalities theorem](toric-all-cardinalities.md) · [Quadratic transfer](toric-sections.md)

Now $y=I(C)\ge n$. Whenever $y\ge t-2$, we have $F_t(y)\ge0$: the polynomial is increasing on $[t/2,\infty)$ and $F_t(t-2)=2/t$ for $t\ge4$ (for $t=3$ the polynomial is positive everywhere). Thus $i=0\le F_t(y)$ and the same transfer applies. We can assume $t\ge n+3$. The theorem for boundary summands with at most nine points handles $n\le9$, so we can further assume $n\ge10$. [Small boundary summands](small-boundary.md)

## An estimate using the extreme rows

Choose a direction and order the occupied parallel lines of $A$ and $B$ from bottom to top. Write $r+1,s+1$ for their respective counts and $u_j=|A_j|-1,v_k=|B_k|-1$ for the widths measured by cardinality. Then
$$
\tau(C)-\tau(A)-\tau(B)\ge s(u_0+u_r)+r(v_0+v_s).             \tag{1}
$$
Here is the counting argument. Set $2T_A=u_0+u_r+2\sum_{0<j<r}u_j$. The exact expression for $\tau(A)$ is $2T_A$ plus the number of missing hull endpoints on all intermediate rows. At a strictly intermediate height the hull slice is a nondegenerate segment, so a singleton row can miss one or both of its endpoints. The same identity holds for $B,C$. A monotone path of row pairs from $(0,0)$ to $(r,s)$ selects strictly increasing sum heights, and their row widths are at least $u_j+v_k$ by the ordered one-dimensional sumset bound.

Take the path of all horizontal then all vertical steps. Every selected nonextreme pair has at most one intermediate input row. If its left input hull endpoint is missing, the leftmost point of $D=A_j+B_k$ lies strictly inside the full sum-hull slice on that side. Either this endpoint of the sum hull itself is unoccupied, giving a missing-endpoint contribution, or the full sum-row contains an extra point strictly left of $D$, contributing two units to twice its width. The right-side argument is identical and the two possible extra points are distinct. Each intermediate input row is visited once, so all of its deficits are recovered. Summing the widths with weight one at the two extreme heights and two at other heights yields $2T_A+2T_B+2s u_r+2r v_0$: on each step sum the widths at its two ends. The path in reverse step order gives $2T_A+2T_B+2s u_0+2r v_s$ and the same deficits. Taking their average yields (1).

Let $m$ be the largest number of sites on an edge of $\operatorname{conv} A$. Choose an edge realizing $m$ as the bottom row. Every intermediate row of $A$ contains at most two points, as all sites of $A$ are on the boundary. The intermediate rows of $B$ have at most two points each, plus at most one extra point across all of them. Consequently $v_0+v_s\ge\max(0,t-2s)$. If $r=1$ then $A$ itself has only two rows and the one-tight-summand result applies. Otherwise $r\ge2$. [Row counting and one-tight-summand theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition)

If $m\ge5$, (1) gives mixed gain at least $4s+2\max(0,t-2s)\ge2t\ge2\sqrt{at}$. Suppose $m=4$. If $r=2$, the extreme rows have at most four sites each and the intermediate row at most two. As $n\ge10$, the counts must be $4,2,4$. Both intermediate sites are hull endpoints, so the same one-tight-summand theorem applies. We may take $r\ge3$. Let $b_0$ count the sites in the matching bottom row of $B$. Each of the two relative-interior sites of the bottom edge of $A$ has just one supporting outward normal. Adding any $B$ site outside $B_0$ therefore produces an interior point of $C$: the two summands have no common supporting normal. On each of the $s$ other rows this gives at least $|B_j|+1$ distinct sums. Thus $y\ge t+1-b_0+s$. If $y<t-2$, integrality gives $b_0\ge s+4$, and $v_0+v_s\ge\max(t-2s,s+3)$. By (1) the mixed gain is at least $3s+3\max(t-2s,s+3)\ge2t$. Indeed the two terms inside the maximum, even with $s$ in place of $s+3$, meet at $s=t/3$. This covers every case with $m\ge4$.

## When every edge has at most three sites

Let $p$ be the number of vertices of $\operatorname{conv}A$. Then $n\le2p$, since counting each edge without its final vertex counts all sites of $A$ exactly once. There is a vertex translate of $B$ with at least $t-\lfloor 2t/p\rfloor$ points strictly inside the sum hull. To see this, fix a boundary site $b$ of $B$. The outward normal directions at $b$ form a closed arc of length less than $\pi$, or a single direction at an edge-interior site. The number of vertex normal cones of $A$ meeting that arc is at most one plus the number of $A$ edge normals in the closed arc. Summing over the $t$ choices of $b$, each of the $p$ edge normals of $A$ meets the normal cones of exactly the occupied $B$ sites on its supporting face. These $p$ counts sum to at most $p+t$: after allowing one per face, the excesses over the distinct supported edges of $B$ sum to at most the total of their numbers of boundary sites minus one, which is $t$. Hence at most $2t+p$ pairs of an $A$ vertex and a $B$ site sum to the hull boundary. Some vertex has at most $1+\lfloor2t/p\rfloor$ incidents; translating all $t+1$ sites of $B$ by it proves the bound. In particular
$$
y\ge\max\{n,\ t-\lfloor2t/\lceil n/2\rceil\rfloor\}.              \tag{2}
$$

Removing the interior point of $B$ preserves its convex hull and the hull of the sumset. The stronger boundary estimate in the proof of Theorem 8, equation (21), therefore gives $\tau(C)\ge2(a+t-2)$. This proves the conjecture whenever $(\sqrt t-\sqrt a)^2\ge4$, in particular for $t\ge4n$. Both boundary subsets have at least four sites here, as required by (21). [Böröczky–Matolcsi–Ruzsa–Santos–Serra, §5](https://arxiv.org/pdf/1812.04117#page=19)

Reverse the cardinal growth estimate. The intrinsic difference lattice of $A$ has rank at least two since $A$ spans the plane. In rank two a hollow polygon has lattice width one or is equivalent to twice a unimodular triangle. The latter contains only six lattice points, and width one would place all $n$ sites on two supporting rows of at most three each. Hence $A$ is admissible for the all-cardinalities result in rank two as well as in higher rank. Write $s=n-1$ and $d=|C|-n-t$. Applying $F_s$ with fixed summand $A$ and test set $B$ gives $d(d+s)\ge2st$. The mixed gain is $d+y$. [Lattice classification and admissibility](toric-all-cardinalities.md)

For $n\ge16$, write $u=t-s\ge4$ and $w=d-s$. If $u\ge2s$ then $t\ge3s>3a$, and $\sqrt t-\sqrt a\ge(2/3)\sqrt a\ge2$, so the original boundary estimate applies. Suppose $u<2s$. We have $d\ge s$, and the reversed growth inequality becomes $w(3s+w)\ge2su$. At $w=u/2$ the left side is strictly smaller than $2su$ because $u<2s$. Hence $w>u/2$. For $4\le u\le6$, integrality gives $w\ge u-2$. With $y\ge n$ this implies $d+y\ge a+t$. For $u\ge7$, put $q=\lfloor2t/\lceil n/2\rceil\rfloor\le4+4(u-1)/n$. Then
$$
q-1-w<3+(u-1)/4-u/2=(11-u)/4\le1.
$$
Since $q,w$ are integers, $w\ge q-1$. Applying (2) in the form $y\ge t-q$ gives $d+y\ge a+t$ again. The arithmetic-geometric mean inequality now supplies $2\sqrt{at}$.

For the remaining $10\le n\le15$ and $n+3\le t<4n$, the checker uses integer square roots to find the least permitted $d$, uses (2) for $y$, and compares the square of their sum with $4at$. Of the 207 parameter pairs, the original boundary estimate covers 133, and reversed growth together with (2) covers the remaining 74. This completes the proof. The case split and its finite verification are a written proof with an external integer calculation. [Exact checker](../../checks/planar-triangulation/one_interior.py)
