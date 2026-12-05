# Two occupied interior sites and rational difference rank at least three

Technical note, December 2, 2026. Cole Dexter and GPT 6.2 Astra.

**Theorem.** Let $B$ be a finite noncollinear planar set with exactly two of its sites strictly interior to its convex hull. Assume the rational vector space spanned by $B-B$ has dimension at least three. Then for every finite noncollinear planar $A$,
$$\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)},\qquad \tau(S)=|S|+I(S)-2.$$
Here $I(S)$ counts the occupied strictly interior sites. There is no bound on the number of boundary sites of either summand. Write $m=|B|=\tau(B)\ge5$.

## A half-unit cardinality estimate

Let $S$ be any nonempty finite planar set, $q=|S|$, $g=|S+B|-q$. As in the [six-site rank-three proof](six-site-rational-rank.md), pack its finitely many cosets of the difference lattice of $B$ far apart inside that lattice. If the rank exceeds three, project in lattice coordinates to $\mathbb Z^3$, preserving the independence of three differences of $B$ and the distinctness of the finitely many sums. This preserves cardinalities; every statement about interiors below is made only in the original real plane.

Put $F(g)=1+g(g-m)/(2m)$ and $\delta=(m-1)/(2m)$. We claim
$$ g\ge m-1,\qquad q\le F(g)+\delta .\tag{1}$$
In addition, $q\le F(g)$ whenever $g\ge2m-2$, with a single possible exception $(m,q,g)=(5,5,9)$.

The ordered sumset estimate gives the first bound. For the other assertions use Gardner–Gronchi Theorems 5.1 and 6.6 in dimension three, where only the fixed summand must have full dimension. The universal minimum growth at $q$ is attained by adding the long simplex $D_m=\{0,e_1,\ldots,(m-3)e_1,e_2,e_3\}$ to the first $q$ nonnegative lattice points in increasing weight $a+(m-3)(b+c)$, ties resolved by descending lexicographic order. For $q\le m-2$ the test segment lies on the first coordinate axis. Its growth is $g_0=m+2q-3$, and
$$2m\big(q-F(g_0)\big)=m-(2q-3)^2\le m-1.$$
The polynomial $F$ increases for $g\ge m-1$, and $F(2m-2)=m-2+2/m$ is already sufficient for these $q$. [Gardner and Gronchi, *A Brunn–Minkowski inequality for the integer lattice*, Trans. AMS 353 (2001), Theorems 5.1 and 6.6](https://doi.org/10.1090/S0002-9947-01-02763-5).

Write $a=q/m$ and $c=((m-3)/(6m))^{1/3}$. Theorem 6.6 gives $g/m\ge 3ca^{2/3}+3c^2a^{1/3}+c^3$. For $m\ge12$ and $q\ge m-2$, one has $c\ge1/2$, $a\ge5/6$. Thus $(3c)^6a\ge(3/2)^6(5/6)>8$ and $3c^2a^{1/3}+c^3\ge (3/4)(5/6)+1/8=3/4$. For $5\le m\le11$ and $q\ge4m$ the same conclusions hold because $c\ge2/5$, $a\ge4$ and $4^{1/3}>3/2$. In both ranges,
$$g/m\ge\sqrt{2a}+3/4\ge (1+\sqrt{1+8a})/2.$$
For the last step square the two nonnegative sides after rearrangement, using $\sqrt{2a}\ge3/8$. This proves $q\le F(g)$ throughout those ranges. For $5\le m\le11$ and $1\le q\le4m$, the [exact checker](../../checks/planar-triangulation/two_interior_shadows.py) computes all 224 long-simplex sumsets. It verifies (1) and identifies just $(m,q,g_0)=(5,5,9)$ with $q\ge m-2$ and $q>F(g_0)$. Here the next integer $g=10$ satisfies $F(g)\ge q$. This proves the claims.

## A companion with an occupied interior site

Write $n=|A|$, $i=I(A)>0$, $C=A+B$, $x=|C|-n$, $y=I(C)-i$. The inclusion $A_{\rm int}+B\subseteq C_{\rm int}$ gives (1) separately in the forms $n\le F(x)+\delta$ and $i\le F(y)+\delta$, and $x,y\ge m-1$. Two distinct interior shifts of $B$ give $n\le i+y-2$, because $A$ occupies at least two lines parallel to their difference and the union adds at least one site on each line. It suffices to show
$$(x+y-m)^2\ge4m(n+i-2),$$
since $x+y-m>0$.

For integers $X,Y$, the identity $4m(F(X)+F(Y)-2)=(X+Y-m)^2+(X-Y)^2-m^2$ identifies the slack available to cover the deficits. If $y\ge x$, take $X=Y=x$ and bound $n+i\le2n\le2F(x)+2\delta$. The available slack $m^2$ exceeds $8m\delta=4(m-1)$. If $x\ge y+m$, take $X=y+m,Y=y$. Here $F(y+m)=F(y)+y$, so $n+i\le2i+y-2\le2F(y)+y+2\delta-2\le F(X)+F(Y)$. In both cases $X+Y\le x+y$ and both square-root sides are nonnegative.

Otherwise $0<x-y<m$. If $x-y\le m-2$, the available slack $m^2-(x-y)^2\ge4(m-1)$ absorbs both deficits. If $x-y=m-1$, then $x\ge2m-2$, so $n\le F(x)$ except possibly at $(m,n,x)=(5,5,9)$. In that case $y=5$ and $i\le2$; $i=2$ is impossible because the two-site long-simplex growth is six, so $i=1\le F(5)$. Thus in every case at most one deficit must be absorbed, and $m^2-(m-1)^2=2m-1>4m\delta$. This proves the result for $i>0$.

## A companion contained in its boundary

Now $i=0$ and $y\ge n+2$ by the two interior translates. If $n\ge m-2$, the nondecreasing minimum growth is at least its value at $m-2$, namely $3m-7$. Monotonicity follows by taking the least $m-2$ input sites in a generic order and then appending the others, each adding a new sum maximum. Hence $x\ge2m-4$ and $x+y-m\ge m+n-2\ge2\sqrt{m(n-2)}$. Assume $n<m-2$, so $x\ge m+2n-3$.

If $A$ has $p\ge4$ hull vertices, there is a vertex translate of $B$ with at least $m-1-\lfloor2(m-2)/p\rfloor\ge\lceil m/2\rceil$ sites strictly inside the sum hull. Indeed the normal cone of each of the $m-2$ boundary sites of $B$ meets at most one more vertex cone of $A$ than the number of $A$ edge normals it contains. Over all these sites the number of contained $A$ edge normals with multiplicity is at most $p+m-2$. This follows by counting one per normal and the excess points on each exposed edge of $B$; over any subset of distinct such edges their total excess is at most $m-2$. Averaging over the $p$ vertices of $A$ gives the stated translate. [Normal-incidence count](one-interior.md#when-every-edge-has-at-most-three-sites). Thus $x+y-m\ge2n-3+m/2=2(n-2)+m/2+1\ge2\sqrt{m(n-2)}$.

It remains to consider triangular $A$. If $n\le9$, the earlier [small boundary summand theorem](small-boundary.md) applies. For $n\ge10$, some edge contains at least five sites because the sum over the three edges of their occupied cardinalities minus one is $n$. Use parallel lines in this edge direction, and let $r+1,s+1$ be the numbers of occupied lines of $A,B$. If $r=1$, $A$ is supported on its two extreme lines, so the [one-tight summand theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition) handles any $B$. If $r\ge2$, the known [extreme-row inequality (1)](one-interior.md#an-estimate-using-the-extreme-rows) gives mixed gain at least
$$4s+2\max(0,m-2s-2)\ge2m-4.$$
Indeed each intermediate $B$ row can have at most two boundary contacts, and altogether there are only two interior $B$ sites, so the total occupancy of the two extreme $B$ rows minus two is at least $m-2s-2$. Since $n<m-2$, this proves the desired mixed gain. All uses of cardinality in the lifted rank-three model and of boundary incidences in the original physical plane have now been combined.

## Independent verification

The first checker enumerates the long-simplex order by increasing weight. An independent checker sorts a bounding tetrahedron, forms the literal sumsets and verifies the same 224 cardinalities, including the sole exceptional tuple. It also tests 2,319,587 boundary values of the transfer estimates. Both scripts use Python's standard library. Run them from the repository root. [First checker](../../checks/planar-triangulation/two_interior_shadows.py) · [Independent checker](../../checks/planar-triangulation/two_interior_shadow_audit.py)

```sh
python3 -I checks/planar-triangulation/two_interior_shadows.py
python3 -I checks/planar-triangulation/two_interior_shadow_audit.py
```

Lean 4.33.1 and Mathlib verify the algebraic step from the two growth estimates and the two-shift inequality to the square-root conclusion for an arbitrary integer summand size. The geometric estimates, the exceptional cardinality and the boundary-only companion case are justified in the written proof. Both Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`. [Lean transfer](../../proofs/planar-triangulation/TwoInteriorTransfer.lean)
