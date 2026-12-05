# Two occupied interior sites in one summand

**Cole Dexter and GPT 6.2 Astra** · mathematical research · December 2, 2026.

**Theorem.** Let $A,B$ be arbitrary finite noncollinear sets in the real plane. If exactly two sites of $B$ lie strictly inside $\operatorname{conv} B$, then
$$\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)},\qquad \tau(X)=|X|+I(X)-2,$$
where $I(X)$ counts the occupied strict interior sites. Neither summand has a cardinality bound. This proves the two-interior-summand case of Conjecture 1. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. Böröczky and Hoffman established the case with exactly one interior site in **each** summand. The earlier project notes settle one interior site against an arbitrary companion and the two-interior case in rational difference rank at least three. The argument below resolves the remaining intrinsic rank-two case by a second hyperplane section and exact arithmetic. [Source conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Böröczky and Hoffman, Theorem 5](https://doi.org/10.2140/involve.2015.8.75) · [One-interior theorem](one-interior.md) · [Rank-three theorem](two-interior-rank-three.md)

Write $m=|B|=\tau(B)\ge5$. The five-site theorem handles $m=5$, and in the remaining proof one may take $m\ge6$. If $\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}(B-B)\ge3$, apply the rank-three theorem just cited. Otherwise a translation and an invertible real-linear change put $B$ in the integer lattice, with $0\in B$ and its differences generating $\mathbb Z^2$. For a nonempty finite test set $S$ in the plane, translate its finitely many occupied lattice cosets into $\mathbb Z^2$ far enough apart that their $B$ enlargements remain disjoint. This preserves $|S|$ and $|S+B|$. We use this operation only to obtain cardinality estimates. All hull incidences below refer to the original physical sets. [Five-site theorem](five-point-summand.md)

## A curve product estimate

The restricted product-dimension inequality used here is classical. Schlesinger gives it for two linear systems restricted to a general hyperplane divisor of an integral nondegenerate curve in characteristic zero, together with the uniform-position theorem. We include its interpolation proof and the incidence argument needed for an arbitrary rational function subspace. The new use here is the resulting charge on each Laurent layer and the transfer to the planar inequality. [Schlesinger, *The Spectrum of Projective Curves*, Theorem 3.3.2 and Corollary 3.3.3, pp. 106–107](https://math.berkeley.edu/publications/spectrum-projective-curves) · [Arbarello–Cornalba–Griffiths–Harris, *Geometry of Algebraic Curves I*, Ch. III §2, pp. 109–112](https://doi.org/10.1007/978-1-4757-5323-3)

**Lemma.** Let $C\subseteq\mathbb P^N$ be an integral, nondegenerate curve of degree $D$, with $N\ge2$. Trivialize its linear coordinate space by any nonzero linear section, obtaining $V\subset\mathbb C(C)$ of dimension $N+1$. For every nonzero finite-dimensional vector space $U\subset\mathbb C(C)$ of dimension $u$,
$$\dim(VU)-u\ \ge\ \min\{D,N-1+\min(u,N)\}.$$

Choose $r=\min(u,N)$ linearly independent rational functions $w_1,\dots,w_r$ in $U$. Work on the dense smooth open part of $C$ where all members of $U$ are regular and the trivializing coordinate does not vanish. For a general hyperplane $H$ the points of its divisor $Z=H\cap C$ lie there, are distinct and are in linear general position in $H$. Uniform position implies the last assertion because the reduced divisor spans $H$: another linear form vanishing on $Z$ would give a constant ratio with the section defining $H$, since the latter has exactly these $D$ simple zeros on the projective normalization. Nondegeneracy then forces proportionality of the two ambient linear forms. Thus at least one $N$-tuple of $Z$ spans $H$ and uniform position gives this for all $N$-tuples. For $N=2$ the assertion follows directly from distinctness on the cutting line.

In addition, every $r$-tuple in $Z$ has independent evaluation vectors for $w_1,\dots,w_r$. To prove this, the dependent ordered $r$-tuples form a proper determinantal locus among the distinct tuples of the open curve: the evaluations span the functional dual, since otherwise a nontrivial combination of the chosen functions would vanish identically. The locus therefore has dimension at most $r-1$. Restrict it to tuples projectively independent in the given embedding. The incident hyperplanes through such a tuple have projective dimension $N-r$. Their union consequently has closure of dimension at most $N-1$ in the dual $\mathbb P^N$. Choose $H$ outside that closed locus and inside the preceding general-position open set. Projectively dependent $r$-tuples do not occur on its divisor by linear general position. This proves the assertion, including the pencil case when the rational map defined by the auxiliary functions has degree greater than one. One chooses $H$ after the space $U$ is given.

The coordinate evaluations on $Z$ have dimension $N$, with every $N$ chosen columns independent, and the auxiliary evaluations have dimension $r$, with every $r$ columns independent. To see that their componentwise products span a space of dimension at least $s=\min(D,N+r-1)$, order any $s$ points. For each successive point number $j$, split the $j-1$ earlier points into two sets of at most $N-1$ and $r-1$ respectively. Choose a member of each space vanishing at its assigned earlier points and nonzero at point $j$. Their product vanishes at all earlier points and is nonzero at the current point; the $s$ product evaluations are independent. Finally the element of $V$ defined by $H$ annihilates the entire divisor, so its products with $U$ give another $u$ independent elements in $VU$ lying in the evaluation kernel. This proves the displayed bound.

## Applying the estimate to a lattice summand

Let $P=\operatorname{conv}B$, $D=2\operatorname{area}(P)$ in intrinsic lattice units, and $V_B$ be the span of the Laurent monomials of $B$ in $R=\mathbb C[X^{\pm1},Y^{\pm1}]$. The monomial torus has irreducible projective closure in $\mathbb P^{m-1}$. A generic hyperplane gives an irreducible curve $C$ with function field $\operatorname{Frac}(R/(h))$, where $h\in V_B$ is its equation. Indeed the torus map is an isomorphism onto the dense torus of its image because the differences generate the lattice. Bertini makes the general section irreducible and smooth on the torus, and the general hyperplane avoids containing any boundary component. The toric degree formula gives $\deg C=D$. Its coordinate sections span a space $\bar V_B$ of dimension $m-1$: if $hp\in V_B$ is nonzero then $P+\operatorname{Newt}(p)=\operatorname{Newt}(hp)\subseteq P$, hence $p$ is constant. Thus $C$ is nondegenerate in its hyperplane $\mathbb P^{m-2}$. [Toric degree, Sturmfels, Theorem 4.16](https://math.berkeley.edu/~bernd/GBCP.pdf#page=24) · [Bertini](https://stacks.math.columbia.edu/tag/0G4C) · [Detailed toric setup](toric-sections.md)

Let $W$ be the Laurent span of the test set $S$ and $Q=V_B W$. Thus $\dim W=|S|$ and $\dim Q=|S+B|$. At level $j\ge0$ set $U_j$ equal to the residue mod $h$ of $h^{-j}(W\cap h^j R)$; define $Z_j$ the same way from $Q$. Write $u_j=\dim U_j$ and $d_j=\dim Z_j-u_j$. The associated graded dimensions telescope, giving $\sum_j u_j=|S|$ and $\sum_j d_j=|S+B|-|S|$. There are finitely many nonzero terms, by additivity of Newton widths and bounded widths in $Q$. Since $1,h\in V_B$, we have $d_j\ge0$ and $\dim Z_{j+1}\ge u_j$. Also $Z_j\supseteq \bar V_B U_j$. The curve estimate therefore gives
$$
  d_j\ge \min(D,m-3+\min(u_j,m-2))\quad(u_j>0),\qquad \sum_{k>j}d_k\ge u_j.
$$
The last sum includes all terminal charges after the final nonempty input. No single generic divisor has to serve all possible test sets.

## A hull with missing lattice sites

Let $b$ and $J$ count all the boundary and interior lattice sites of $P$ respectively. Then $b\ge m-2$, $J\ge2$ and Pick's theorem gives $D=b+2J-2$. In the unsaturated case $D\ge m+1$: the difference $D-m$ counts missing boundary sites once and missing interior sites twice. Scott's inequality $b\le2J+6$ for $J\ge2$ also gives $D\ge2m-12$. [Scott, *On convex lattice polygons*, Theorem, p. 396](https://doi.org/10.1017/S0004972700022826)

Set $\eta=\max(1,m-12)$. Since $2m-5\ge m+\eta$ for $m\ge6$, the lower bound on each positive layer's charge is
$$c(u)=\min(m-3+u,m+\eta).$$
Any nonempty tail of the layers has total budget at least $m-1$, since the first positive layer in that tail needs $c(u)$ and has at least $u$ budget after it.

Write $F(z)=1+z(z-m)/(2m)$ and $\varepsilon=(m-1)/(2m)$. For a nonempty finite test set of cardinality $q$ and total budget $g$ we claim
$$q\le F(g)+\varepsilon,\qquad q\le F(g)\quad\text{if }g\ge2m-2.$$
A deficit over $F$ can occur only on a single positive layer with $g=m-3+2u$ and $(2u-3)^2<m$. Any nonnegative slack in the budget is permitted.

**Proof by the number of positive layers.** For a single such layer of mass $u$, $g\ge u+c(u)$. On the uncapped branch,
$$F(m-3+2u)-u=((2u-3)^2-m)/(2m)\ge-\varepsilon,\qquad
 F(m-2+2u)-u=(2u-2)^2/(2m)\ge0.$$
The function $F$ increases above $m-1$, so a deficit requires the stated budget and $g<m+\sqrt m\le2m-2$. On the capped branch,
$$F(m+\eta+u)-u=F(\eta+u)+\eta\ge1-m/8+\eta>0.$$
This last bound is at least $1/2$ for $6\le m\le12$ and at least $7m/8-11>0$ for $m\ge13$.

If the first positive layer has a nonempty tail with budget $t$, then $t\ge\max(u,m-1)$ and the tail mass is at most $F(t)+\varepsilon$ by induction. We show $F(t+c(u))-F(t)\ge u+\varepsilon$. For $u=1,2$ the respective lower bounds are $(m-2)^2/m$ and $(m-1)(2m-3)/(2m)$, both strictly greater than $u+\varepsilon$ for $m\ge6$. For $u=3$ the difference is $t\ge m-1>3+\varepsilon$. For $u\ge4$ we have $c(u)\ge m+1$, giving at least $t+(2t+m+1)/(2m)\ge u+1$. Monotonicity absorbs surplus charges. This proves both claims.

**A companion with interior sites.** Set $n=|A|$, $i=I(A)$, $x=|A+B|-n$, $y=I(A+B)-i$. Suppose $i>0$. The inclusion $A_{\rm int}+B\subseteq(A+B)_{\rm int}$ allows us to apply the preceding bounds at $(n,x)$ and $(i,y)$, with $x,y\ge m-1$. Each occupied line of $A$ parallel to the difference of the two interior sites of $B$ gains at least one site under the union of the two corresponding shifts. Since there are at least two such lines and all their shifted sites are interior to $A+B$, we have $n\le i+y-2$. For $y\ge x$, use $n+i\le2F(x)+2\varepsilon$ and the identity below at $(x,x)$; its available slack is $m^2$. For $x\ge y+m$, use $n+i\le2i+y-2\le2F(y)+y+2\varepsilon-2\le F(y+m)+F(y)$ and the same identity at $(y+m,y)$. In these cases reducing a gain lowers its positive square-root side. For $0<x-y\le m-2$,
$$(x+y-m)^2-4m(F(x)+F(y)-2)=m^2-(x-y)^2\ge4(m-1)=8m\varepsilon.$$
This covers both errors. If $x-y=m-1$, then $x\ge2m-2$, so $n\le F(x)$ exactly and the slack $2m-1$ exceeds $4m\varepsilon$. We have therefore proved $(x+y-m)^2\ge4m(n+i-2)$ with $x+y-m>0$. Since $x+y=\tau(A+B)-\tau(A)$, this is the claimed triangulation inequality.

**A companion on its own boundary.** If $i=0$ and $n\le9$, use the small boundary summand theorem by symmetry. For $n\ge10$ the two interior shifts still give $y\ge n+2$. The budget gives
$$x\ge\min(m-3+2n,2m-4).$$
In fact two or more positive layers cost at least $2(m-2)$. A single positive layer has $u=n$, so $x\ge\min(m-3+2n,m+\eta+n)$; the second term is at least $2m-4$ by $n\ge10$ and $\eta\ge\max(1,m-12)$. If $x\ge2m-4$, then $x+y-m\ge m+n-2\ge2\sqrt{m(n-2)}$. Otherwise $x\ge m-3+2n$ and $n<m-2$.

Suppose $A$ has $p\ge4$ hull vertices. Each boundary site of $B$ has a normal cone intersecting at most one more $A$ vertex cone than the number of $A$ edge normals it contains. Over the $p$ edge normals the incidence count with the boundary of $B$ is at most $p+m-2$: allow one site per direction and sum the excess sites over distinct exposed edges of $B$. Thus at least one vertex translate of $B$ has at most $1+\lfloor2(m-2)/p\rfloor$ sites on the sum boundary. It follows that $y\ge\lceil m/2\rceil$ and $x+y-m\ge2(n-2)+m/2+1\ge2\sqrt{m(n-2)}$.

For triangular $A$, some edge contains at least five sites since $n\ge10$. Choose that direction for parallel rows and write $r+1,s+1$ for the occupied row counts of $A,B$. When $r=1$ the one-tight-summand theorem applies. When $r\ge2$, the extreme-row inequality gives $x+y-m\ge4s+2\max(0,m-2s-2)\ge2m-4$. Indeed each of the $s-1$ intermediate rows of $B$ has at most two boundary sites, and together they have at most two interior sites. The bound suffices since $n<m-2$. [Normal-incidence and extreme-row proofs](one-interior.md) · [Small boundary summands](small-boundary.md) · [One-tight-summand theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition)

## A saturated hull

Here $B$ contains every lattice point of $P$, and Pick gives $D=m$.

**A width-two bound.** The two interior lattice points must be consecutive on their line since all intervening lattice points are interior. Use a unimodular affine map to place them at $(0,0),(1,0)$. If $(z,h)$ is a vertex with $h\ge2$, its combinations with the full closed unit interior segment, with coefficient $1/h$ at the vertex, give strictly interior points at height one with abscissae in $[z/h,(z+h-1)/h]$. This interval contains $\lceil z/h\rceil$. The reflected argument rules out vertices of height $\le-2$. There are vertices at both heights $-1,1$ because the two given sites are interior. This width statement also follows from the lattice-width classification of Castryck and Cools. [Theorem 4](https://doi.org/10.1007/s10801-011-0304-6)

Let $a,b$ be the lattice lengths of the bottom and top faces, allowing zero for a singleton, and let $e$ count the integral endpoints of the hull slice at height zero. Each endpoint is either a vertex or the midpoint of an edge joining opposite outer rows, hence integral or half-integral. Its open interval contains exactly two integers; its length is therefore $2+e/2$. Convexity gives $(a+b)/2\le2+e/2$. Saturation gives $m=a+b+4+e\le8+2e$. In particular $m\le12$. If $m\ge11$, both slice endpoints are integral and occupied. The sole intermediate row is therefore boundary-tight, and the prior one-tight-summand theorem proves the triangulation inequality for every companion, including companions whose row heights are arbitrary real numbers.

**Finite size at $5\le m\le10$.** For any nonempty finite test set $X$, write $g=|X+B|-|X|$. In the hyperplane filtration the uniform-position lemma gives charge at least $c(u)=\min(m,m-3+u)$ for each occupied layer of size $u$. (It suffices to use a rational subseries of dimension $\min(u,3)$.) In addition the later charges, including the terminal reserve, sum to at least $u$. The sum of charges is at most $g$. Therefore $|X|\le f(g)$, where $f(0)=0$ and
$$
 f(g)=\max\big(\{f(g-1)\}\cup\{u+f(g-c(u)): u\ge1,\ g-c(u)\ge u\}\big).
$$
Write $E_m(g)=\lfloor(g(g-m)+3m-1)/(2m)\rfloor$. The [exact check](../../checks/planar-triangulation/two_interior_uniform.py) verifies $f(g)\le E_m(g)$ whenever $f(g)>0$ for $0\le g\le3m$. Above this base every argument $g-c(u)$ is at least $2m$. For $u\ge3$ the exact difference $E_m(g)-E_m(g-m)=g-m$ covers $u$. For $u=1,2$ the unfloored difference $c(u)(2g-m-c(u))/(2m)$ exceeds two when $g>3m$. The envelope is increasing in this range. This proves $|X|\le E_m(g)$ for every nonempty test set, including test sets in several real cosets (pack the finitely many components before applying the hyperplane argument).

Put $n=|A|$, $i=I(A)$, $x=|A+B|-n$, $y=I(A+B)-i$. Both gains are at least $m-1$ when $i>0$, since all sums from $A_{\rm int}+B$ are interior. Then $n\le E_m(x)$ and $i\le E_m(y)$ by monotonicity for $g\ge m-1$. The two shifts of $A$ by the interior sites of $B$ give $n\le i+y-2$ since a noncollinear $A$ occupies at least two lines parallel to the difference of the shifts. If $i=0$, the prior boundary theorem handles $n\le9$; otherwise $y\ge n+2\ge12$ ensures $i\le E_m(y)$ and puts both gains in the increasing range.

Set $X=\min(x,y+m)$, $Y=\min(y,X)$, $d=X-Y\in[0,m]$. The identity $E_m(Y+m)=E_m(Y)+Y$, together with $n\le i+y-2$ and $i\le n$, preserves the two bounds $n\le E_m(X)$ and $i\le E_m(Y)$. Let $r(z)=(z(z-m)+3m-1)\bmod 2m$. Direct expansion gives
$$
 (X+Y-m)^2-4m(E_m(X)+E_m(Y)-2)
       =(m-2)^2-d^2+2(r(X)+r(Y)).
$$
For $d\le m-2$ the right side is nonnegative. For $d=m-1$ use $r(z+m)=r(z)$; the minimum adjacent residue sum, computed by the checker, is $m-1$ for each of the six values of $m$. Thus $2(r(X)+r(Y))\ge2m-2>2m-3$, as required. For $d=m$, $Y=y$ and $n\le i+y-2\le E_m(X)-2$, adding $8m$ units of slack, more than $m^2-(m-2)^2$. Hence $(x+y-m)^2\ge4m(n+i-2)$ with positive square-root side, as required. This proves the saturated case for arbitrary noncollinear $A$ independent of $n$.


## Verification and scope

The geometric argument and its algebraic-geometry inputs are written proofs. The following standard-library calculation verifies the initial budgets and the complete residue tests for the saturated case; the induction above applies to every larger budget.

~~~sh
python3 -I checks/planar-triangulation/two_interior_uniform.py
~~~

The project already includes a Lean proof of the positive-interior transfer from two half-unit cardinality estimates. Its hypotheses hold in the unsaturated case. The curve lemma, toric geometry, width-two reduction, and boundary-incidence argument are justified in the written proof above. [Verified transfer](../../proofs/planar-triangulation/TwoInteriorTransfer.lean)

Lean 4.33.1 also checks the adjacent residue bound for every integer $y$ and every $5\le m\le10$, and its squared transfer under the two integer floor bounds. Both new formal statements use only `propext`, `Classical.choice` and `Quot.sound`. [Lean residue transfer](../../proofs/planar-triangulation/SaturatedResidues.lean)
