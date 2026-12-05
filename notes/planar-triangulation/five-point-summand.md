# The planar triangulation inequality with a five-point summand

Cole Dexter and GPT 6.2 Astra · technical note

**Theorem.** Let $A,B$ be finite noncollinear subsets of the real plane. If at least one of them has at most five points, then
$$
\sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)} .
$$
Here $A+B=\{a+b:a\in A,\ b\in B\}$ and $\tau(X)=|X|+I(X)-2$, where $I(X)$ is the number of occupied sites strictly inside the convex hull. Euler's formula identifies this quantity with the number of triangles in any straight-line triangulation using all the occupied sites. Matolcsi and Ruzsa's question allows both summands to have arbitrary finite cardinality. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Original Conjecture 1](https://doi.org/10.1007/s00454-019-00131-9)

The published three-point case and the existing four-point theorem handle the smaller cardinalities. For five points the boundary theorem handles zero interior sites and the one-interior theorem allows any companion. The only remaining configuration consists of the three vertices of a triangle and two strictly interior sites. For this configuration $\tau(B)=5$. The proof below allows arbitrary real coordinates. [Three-point case](https://arxiv.org/abs/1812.04117) · [Four points](../arxiv-1812.04117-four-point-summand.md) · [Boundary theorem](small-boundary.md) · [One interior site](one-interior.md)

## A sharp growth estimate

For every finite nonempty planar $X$, put $g=|X+B|-|X|$ and define
$$ H(z)=\left\lfloor\frac{z^2-5z+14}{10}\right\rfloor . $$
We claim $|X|\le H(g)$. The following two geometric steps give the estimate.

1. Choose a pair of $B$-sites such that projection along their common line gives four real heights $T$ which do not fit in any five-term real arithmetic progression. Such a direction exists by the barycentric coordinate argument. Along a triangle edge the heights are $0,r,s,1$. If four distinct heights of this form fit in five slots, the two interior coordinates have a common denominator at most four. Classifying the two differing barycentric rows leaves one exceptional shape, which has a suitable direction through a vertex and an interior site. For this $T$, adding it to $u$ real heights gives at least $u+3,u+4,u+5$ heights for $u=1,u=2,u\ge3$, respectively. The proof classifies repeated positive differences of four points and allows incommensurable distances. [Real projection and sumset lemmas](five-site-real-heights.md)
2. Use coordinates along and transverse to the chosen direction. Replace each nonempty fiber of each set by the initial integer interval of the same size, retaining its original transverse height. At each output height, the compressed sum fibers are nested intervals. Their largest length is a lower bound on the size of the original sum fiber, by the ordered one-dimensional sumset inequality. Thus compression can only decrease $g$. The compressed $B$ has four sites on row zero and one on row one. At a row of the compressed $X$ with $u$ sites, the growth costs at least $3,4,5$ according to the three size ranges above. The shifted row from the second level of $B$ forces the sum of subsequent costs to be at least $u$. Summing these two restrictions gives $|X|\le H(g)$, since $H(z+5)=H(z)+z$. The small rows and final output-only row are accounted for in the layer proof. [Fiber compression and exact layer bound](five-site-compression.md)

The determinant-five triangle realizes equality for arbitrarily large inputs. Its integer dilates show that the constant in the numerator cannot be lowered even by one. [Ehrhart calculation and examples](ehrhart-correction.md)

## From growth to triangulations

Write $C=A+B$, $n=|A|$, $i=I(A)$, $x=|C|-n$, $y=I(C)-i$. The growth theorem gives $n\le H(x)$, with $x\ge4$ by the ordered sumset bound. Adding $B$ to the occupied interior sites of $A$ gives only interior sites of the sum hull whenever $i>0$, so $i\le H(y)$ by monotonicity on the relevant range. If $i=0$, the same bound follows from $H(y)\ge0$. Moreover each interior point of $B$ translates all of $A$ into this interior. Along each line parallel to the difference of these two points, the second translate contributes a last site beyond the first. Noncollinearity gives at least two occupied lines. Thus $n\le i+y-2$ and $y\ge n-i+2\ge5$.

To see why the integer constant suffices, put $a=\min(x,y+5)$ and $b=\min(y,a)$. Monotonicity, $H(y+5)=H(y)+y$ and $i\le n$ give $n\le H(a)$ and $i\le H(b)$. Set $d=a-b\in\{0,\dots,5\}$ and let $r(z)$ be the remainder of $z^2-5z+14$ modulo 10. Then
$$
(a+b-5)^2-20(H(a)+H(b)-2)=9-d^2+2(r(a)+r(b)).
$$
For $d\le3$ this is nonnegative. For $d=4$, the remainder sums for $b\bmod5=0,1,2,3,4$ are $4,4,8,16,8$. For $d=5$ we have $b=y$ and $n\le i+b-2\le H(a)-2$, gaining 40 units of slack. It follows that
$$ (x+y-5)^2\ge20(n+i-2). $$
Both sides admit the required nonnegative square roots. Since $x+y=\tau(C)-\tau(A)$ and $\tau(B)=5$, this proves the theorem.

## Verification and priority

The projection, one-dimensional growth, fiber compression and planar inclusions have written proofs. Lean verifies the row-budget bound on arbitrary admissible lists, the integer floor calculation, and the square-root transfer under the displayed growth and interior hypotheses. A second argument obtains the rational-rank-at-least-three subcase directly from Gardner and Gronchi's lattice theorem. The cited sources and their later citations were checked for this five-point statement; that search located the earlier special cases. [Lean row bound](../../proofs/planar-triangulation/LayerBudget.lean) · [Lean transfer](../../proofs/planar-triangulation/FloorTransfer.lean) · [Independent higher-rank proof](five-point-rank-three-audit.md) · [Lattice projection check](five-site-lattice-projections.md)
