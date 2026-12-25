# Choosing a stereographic pole to minimize projected hull volume

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

[Manfred Weis's question](https://mathoverflow.net/questions/258067) asks for an algorithm in arbitrary dimension. **Triangulate the boundary of the original hull once.** There is then a single formula for the objective, valid even when the projected hull changes its faces. It gives both an exact algorithm for algebraic data and a finite approximation procedure with a provable error bound.

Translate and rescale to the unit sphere $S^n$, write $P$ for the distinct sites, and allow poles $s\in S^n\setminus P$. Projection onto the antipodal tangent plane $s\cdot q=-1$ is
$$
Q_s(p)=s+\frac{2(p-s)}{1-s\cdot p}.
$$
Write $K=\operatorname{conv} P$ and $V(s)=\operatorname{vol}_n\operatorname{conv} Q_s(P)$. Multiply the result by the original radius to the power $n$ to recover volume in the original units.

## Degenerate cases and the circle

For zero or one site the volume is zero in positive dimension. When $n\ge2$ and $K$ is not full dimensional, choose an affine hyperplane containing $P$. If there are at least two sites this hyperplane cuts the sphere in a positive-radius $(n-1)$-sphere. Choose any point of this sphere outside $P$ as pole. All the rays stay in the hyperplane, so its intersection with the antipodal tangent plane contains the projected hull and the volume is zero.

On the circle with at least two sites, take the midpoint of a largest empty gap of angular width $\Delta$. The minimum length is $4\cot(\Delta/4)$. Indeed the projected coordinate at relative angle $\alpha$ is $2\cot(\alpha/2)$, decreasing for $0<\alpha<2\pi$. If a pole divides its gap into parts $a,b$, the extreme sites are the endpoints and their projected distance is
$$
2\cot(a/2)+2\cot(b/2)=\frac{2\sin((a+b)/2)}{\sin(a/2)\sin(b/2)} .
$$
The denominator is maximal at equality of $a,b$, and the midpoint value decreases with gap width.

## One formula for all poles

Suppose henceforth that $K$ has dimension $n+1$. Triangulate each boundary facet into $n$-simplices with vertices in $P$, for instance by recursively coning from the first vertex in a fixed ordering. Let $\mathcal T$ be the resulting list. For $F=[p_0,\ldots,p_n]$ put $D_F(s)=\det [p_i-s]_{i=0}^n$ with vectors as rows. Then
$$
\boxed{\displaystyle V(s)=\frac{2^{n-1}}{n!}
\sum_{F\in\mathcal T}
\frac{|D_F(s)|}{\prod_{p\in F}(1-s\cdot p)} .} \tag{1}
$$
All denominators are positive. Each determinant is affine in $s$, since terms using $s$ in two rows vanish.

Indeed $s\notin K$ by strict convexity of the unit ball. Projection maps a convex hull onto the convex hull of the projections. The weights of a convex combination become proportional to the old weights times $1-s\cdot p$, a reversible operation. Thus $Q_s(K)$ is exactly the hull in question.

Almost every point in this image is covered by exactly two projected boundary simplices. To see this, exclude the images of all simplex boundaries and all simplices with $s$ in their affine hull. Those images have dimension below $n$. The ray to a remaining image point intersects $K$ in a closed segment, whose two endpoints lie in relative interiors of boundary simplices. The intersection is transverse to the facet at each such endpoint, so the segment has positive length. Convexity ensures that these are its only two boundary points.

The simplex with apex $s$ and base $Q_s(F)$ has height two. Hence $n!$ times the base volume is half the absolute determinant of the rows $Q_s(p_i)-s$. Scaling the rows in $D_F(s)$ gives the corresponding numerator and denominator. Summing the projected volumes and dividing by two for double coverage proves (1).

## Existence and a quantitative exclusion of sites

Choose a closed ball of radius $\rho>0$ about $b$ inside $K$. The centroid of a full simplex of sites with the minimum distance to its facets gives one choice. The central slice of this ball parallel to $s^\perp$ projects to an $n$-ball about $Q_s(b)$ of radius $2\rho/(1-s\cdot b)\ge\rho$. We have
$$
\|Q_s(b)-s\|\le 4/\rho,\qquad
\|Q_s(p)-s\|=4/\|p-s\|\quad(p\in P).
$$
For the inequality use $1-s\cdot b\ge\rho$. The projected hull contains the cone with apex $Q_s(p)$ and base a central $(n-1)$-disk of radius $\rho$ perpendicular to $Q_s(p)-Q_s(b)$. With $\kappa_j$ the unit $j$-ball volume, this gives
$$
V(s)\ge A\left(\frac4{\|p-s\|}-\frac4\rho\right),\qquad
A=\kappa_{n-1}\rho^{n-1}/n .
$$
Thus $V$ diverges at every site. If $B$ is the objective at any trial pole then every pole with value at most $B$ satisfies
$$
\min_{p\in P}\|s-p\|\ge\delta=\frac4{B/A+4/\rho}.
$$
Continuity on this compact region proves existence. In computations one can replace $\kappa_{n-1}$ with the smaller algebraic volume $(2/\sqrt{n-1})^{n-1}$ of an inscribed cube.

## Two algorithms

**Exact minimization for real algebraic input.** Introduce one variable $u_F\ge0$ with $u_F^2=D_F(s)^2$ for each simplex. Encode $V(s)\le v$ by (1) with $u_F$ in the numerator and clear the positive denominators. Impose $\|s\|^2=1$ and $1-s\cdot p>0$ for every site. This is a finite system of polynomial sign conditions.

Project the feasible set onto the $v$ axis by real quantifier elimination. It is the closed ray $[v_*,\infty)$ by existence. Take the left endpoint and use real algebraic sample-point lifting at $v_*$ to get an optimal $s$. This also gives a description of all minimizers if desired. Cylindrical algebraic decomposition suffices. The method can be expensive but has no generic-position requirement. With arbitrary exact real parameters the same construction gives a semialgebraic description over the input field, with decisions requiring exact comparisons.

**Certified additive accuracy.** On the region at distance at least $\delta/2$ from the sites, let $d=n+1$ and $\beta=\delta^2/8$. A Lipschitz constant in chordal distance is
$$
C=\frac{2^{n-1}}{n!}\,|\mathcal T|
\left(d\,2^{d-1}\beta^{-d}+2^d d\,\beta^{-d-1}\right).
$$
Indeed, the absolute determinant is bounded by $2^d$ by Hadamard and changes by at most $d2^{d-1}\|s-s'\|$ by replacing one row at a time. Every denominator factor is at least $\beta$. Telescoping the product of their reciprocals gives the second term. No path between the two poles is needed for this estimate.

For requested error $\varepsilon>0$, set $h=\min(1/2,\delta/2,\varepsilon/C)$. Choose a positive integer $k\ge\sqrt{d}/h$ and normalize all nonzero integer vectors with coordinates between $-k$ and $k$ to unit length. This is an $h$-net. Round $ks$ to the nearest integer vector, divide by $k$ and normalize. Rounding before normalization costs at most $\sqrt d/(2k)$, and normalization costs at most the same again. Discard candidates within $\delta/2$ of any site and minimize (1) over the rest. A point within $h$ of an actual optimum survives. The returned pole has volume at most $v_*+\varepsilon$.

The [Lean file](../proofs/mo-258067-determinants.lean) verifies the determinant scaling and projected Gram determinant identity for a simplex. Double coverage, coercivity and the algorithm are written arguments. The [exact examples](../computations/stereographic.py) compare (1) with direct planar convex hull areas for rational poles, including poles on extended facet planes.
