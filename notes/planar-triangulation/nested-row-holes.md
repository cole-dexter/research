# Deep missing lattice sums in strictly nested polygons

Cole Dexter and GPT 6.2 Astra. technical note, December 2, 2026.

Even when a lattice translate of one polygon lies strictly inside another, their occupied lattice sum can miss a positive fraction of the sites in the geometric sum. The missing sites can include an entire square whose distance from the sum boundary grows without bound. In the family below, all tangent-cone sums at the vertices contain every lattice site in their cones. The example attains the adjacent-row gap estimate exactly. [General row bound](lattice-row-holes.md)

## Finite row counts

Take positive integers $a,L,m,q,w$ and polygons
$$
 P=\{(x,y):0\le x\le L,\ 0\le y\le a+x\},\qquad
 Q=\{(x,y):0\le x\le q,\ mx\le y\le mx+w\}.
$$
Both summands consist of **all** lattice sites in their polygons. At an integer output coordinate $X$, write $X=i+j$ with $i\in[0,L]$, $j\in[0,q]$. For each allowable integer $j$, the sums have all integer ordinates in
$$
 I_j=[mj,(m-1)j+a+w+X].
$$
The interval endpoints are nondecreasing in $j$. The geometric row of $P+Q$ runs from the first lower endpoint to the last upper endpoint: real $j$ ranges over an interval with integral endpoints and these extremal ordinates are attained there. Thus the number of missing sites on the row is the sum of the positive gaps between consecutive $I_j$.

Write $z_+=\max(0,z)$. The gap at the transition $j\to j+1$ is $(m-a-w-1-i)_+$ with $i=X-j$. As $X$ varies, the transitions correspond bijectively to $(i,j)\in\{1,\ldots,L\}\times\{0,\ldots,q-1\}$. Hence the exact total number of missing sites is
$$
 H(P,Q)=q\sum_{i=1}^{L}(m-a-w-1-i)_+ . \tag{1}
$$
For independent positive integer dilations $kP,\ell Q$, substitute $ka,kL,\ell q,\ell w$ for $a,L,q,w$, keeping the slope $m$. In particular, at common scale $k$ all sites are attained precisely when $k(a+w)\ge m-2$. This criterion concerns this family.

## Strict containment and distance from the boundary

For $n\ge2$, choose $a=1$, $m=8n$, $w=2n$, $q=2$, $L=20n+6$. The translate $Q+(18n+1,1)$ lies in the strict interior of $P$. Its bottom is above zero, both of its vertical sides are strictly inside the horizontal range of $P$, and its maximum of $y-x$ is $-2<1$. Both inputs have unbounded interior counts; in particular $Q$ has $2n-1$ interior sites on its middle line. Formula (1) gives
$$
 H(P,Q)=(6n-2)(6n-3).
$$

Every lattice site in $[2n,3n]\times[6n,7n]$ is absent. Its ordinate exceeds the top of $I_0$, which is at most $5n+1$, and is below $8n$, the next attainable lower endpoint. Yet $[2,L]\times[0,18n]\subseteq P+Q$: on that range of $X$, $j=0$ attains ordinate zero and $j=2$ attains at least $18n$. The displayed missing square consequently has distance at least $2n-2$ from the boundary of $P+Q$ in the ordinary coordinate $\ell_\infty$ norm.

The ordinary area of $P$ is $200n^2+O(n)$, and that of $Q$ is $4n$. For the mixed term $\operatorname{area}(P+Q)-\operatorname{area}(P)-\operatorname{area}(Q)$, extrude $P$ along $(1,m)$ by $q$ steps and vertically by $w$ steps. This term is $q(mL+a)+wL=360n^2+O(n)$. The lattice boundary lengths of $P,Q$ are $3L+2a$ and $2q+2w$ and add under Minkowski addition. Pick's theorem therefore gives $|(P+Q)\cap\mathbb Z^2|=560n^2+O(n)$. The missing fraction tends to $9/140$.

## Why every vertex test passes

At a vertex of the sum choose an exposing covector with nonzero vertical coordinate. Its two exposed summand faces are vertices. Every vertex of both summands is the endpoint of a nontrivial vertical segment in that summand. Thus both inward tangent cones contain the same vertical ray, directed downward for positive vertical component of the covector and upward for negative. Both cones lie in the pointed tangent cone of the sum. Their angular intervals meet, so their union is their Minkowski sum. Every lattice vector in that sum cone belongs to one of the two input cones and decomposes there by using zero in the other. This holds at every sum vertex and every common dilation.

The triangulation inequality itself holds for the exhibited pair: every intermediate integral row of $P$ has both hull endpoints occupied, so the earlier boundary-row theorem applies. The family measures the error of a local certificate for complete lattice-point addition and the cost of using the entire geometric sum in a triangulation count. [Boundary-row theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition) · [Saturated-pair hole identity](lattice-models.md#saturated-polygons-and-missing-sums)

Beck, Delgado, Gubeladze and Michałek already exhibited very ample three-dimensional polytopes with arbitrarily many holes and calculated an exact gap vector in Theorem 3.3. Their displayed unit-square construction has, in two opposite layers, a unit square and a sheared unit square; adding those two layers gives the same elementary separated-interval mechanism. See also their discussion following Theorem 3.3 for earlier examples with deep gaps. Here the two actual planar inputs are strictly nested after translation, have growing interior counts, and admit the explicit bidegree and planar depth computations above. [Journal article](https://doi.org/10.1007/s10801-014-0577-7) · [Theorem 3.3 and the two layers](https://arxiv.org/pdf/1307.7422#page=8)

Run `python -B checks/planar-triangulation/nested_row_holes.py` from the repository root to reconstruct small examples as literal sums, check containment, and compare with (1). [Exact replay](../../checks/planar-triangulation/nested_row_holes.py)
