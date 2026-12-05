# A lattice-width cutoff for every pair of filled triangles

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let two nondegenerate triangles be filled in the same planar lattice. If neither contains a lattice translate of the other, the known interpolation bound proves the planar triangulation inequality. Otherwise translate the smaller triangle $Q$ into $P$. Denote their doubled lattice areas by $T,t$, their boundary lattice lengths by $a,b$, and the number of lattice translations taking $Q$ into $P$ by $e$. Write $w$ for the lattice width of $P$, the smallest range of any primitive integral linear functional on $P$.

**Theorem.** If $T\ge1024w^5$, the actual number of translations satisfies
$$
                 2e+2-a-b\le(\sqrt T-\sqrt t)^2.                 \tag{1}
$$
Consequently the original triangulation inequality holds for these pairs. The constant is a sufficient cutoff. The proof treats every smaller triangle, including triangles with different side directions and areas arbitrarily close to either $0$ or $T$ relative to $T$. In particular, at each fixed bound on the lattice width of $P$, only finitely many pairs up to lattice equivalence and translations need any other test. A second consequence below describes the possible affine shapes along any sequence of failures with unbounded area. [Original planar conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Interpolation and the translation criterion](triangle-fixed-points.md#reduction-to-counting-translations)

## The lengths of the translation intervals on integer lines

Take the lattice to be $\mathbb Z^2$, and use unimodular coordinates in which the chosen width functional is height. Independent integer translations put the bottom heights at zero. The height intervals are then $[0,w]$ and $[0,u]$ with $1\le u\le w$. Let $W=w-u$. The nonempty real intervals of allowable horizontal translations at shifts of integer height $j$ have $0\le j\le W$. Write $\ell_j$ for their lengths, taking length zero also at an empty interval. A singleton can contain one lattice point. Thus
$$
                e\le \sum_{j=0}^W \ell_j+W+1.                     \tag{2}
$$

Let $r,s$ be the middle heights of the three vertices, with repetition. The horizontal chord length $f$ of $P$ is a tent of height $H=T/w$ with peak at $r$. The corresponding maximum for $Q$ is $K=t/u$ at $s$. An endpoint peak means the triangle has a horizontal side. Containment up to translation gives $H\ge K$. If $W=0$ all feasible shifts lie on one line and the earlier collinear theorem proves (1). Take $W>0$ henceforth. For a nonempty shift interval, the bottom, top and widest chords of $Q$ give
$$
          \ell_j\le\min\{f(j),f(j+u),f(j+s)-K\}.                  \tag{3}
$$

Put $m=r-s$ and clip it to $[0,W]$ to obtain the integer $m'$. All the $\ell_j$ are bounded by the tent $g$ on $[0,W]$ of height $H-K$ with peak $m'$. To see the rising bound when $0<m\le W$, the first and third terms in (3) are bounded above by affine functions of slope $H/r$. Their minimum has nonpositive intercept and value at most $H-K$ at $m$. If $m>W$, the same line has value at most $H-K$ at $W$ by monotonicity. Hence in either case that bound lies below the ramp from zero to $H-K$ on $[0,m']$. Reflecting all heights treats the decreasing bound. Empty intervals satisfy the nonnegative bound automatically. This proof uses a slope only when its denominator is positive, including for endpoint peaks.

Write $S=2\sum_j\ell_j$, and let $B_h$ be the sum of the lattice lengths of the horizontal sides of both inputs (zero for an input without one). The trapezoidal rule is exact for $g$ since its peak is integral. The two endpoint lengths $\ell_0,\ell_W$ sum to at most the length of a horizontal side of $P$, with sum zero if it has none. Indeed they are controlled by the corresponding extreme sections of $P$, and a triangle has at most one horizontal side. Consequently
$$
                      S\le W(H-K)+B_h.                            \tag{4}
$$
This comparison holds even if the two ends and the peak of the *real erosion* triangle have nonintegral heights. The exact replay below computes its actual interval lengths.

## A uniform strict gain, or a positive real vertex correspondence

Set $U=u/w$, $D=K/H$, $L=H-K$. We show that, except in a case already settled by the vertex correspondence theorem,
$$
         (\sqrt T-\sqrt t)^2-S+B_h\ \ge\ \frac{T}{256w^4}.        \tag{5}
$$

The difference between $(\sqrt T-\sqrt t)^2$ and $W(H-K)$ is $T(\sqrt U-\sqrt D)^2$. For $|U-D|\ge1/(8w^2)$ this is at least $T/(256w^4)$ since $\sqrt U+\sqrt D\le2$. Assume $|U-D|<1/(8w^2)$. As $1/w\le U\le1-1/w$, both $K$ and $L$ exceed $H/(2w)$.

* If $Q$ has a horizontal side, the proof of (4) already works with only $P$'s horizontal contribution, so $K$ is available as extra gain. If only $P$ has one, take it to be the bottom by reflection. Then $\ell_W=0$ and $\ell_0\le f(u)=H(1-u/w)$ by the opposite vertex of $Q$. The unused boundary contribution is at least $Hu/w$.
* Suppose neither input has a horizontal edge. Then $\ell_0=\ell_W=0$. If $m\notin(0,W)$, the endpoint-peak tent $g$ has value $L$ at an endpoint already known to have length zero. Thus $S\le WL-L$.
* Let $0<m<W$. If $sw\ne ru$, at least one of $s/r$ and $(u-s)/(w-r)$ exceeds their weighted average $U$ by at least $1/w^2$. This follows by subtracting $U$, with respective numerators $sw-ru$ and $ru-sw$. At $m$, (3) gives
  $$
     \ell_m\le H\big[1-\max\{s/r,(u-s)/(w-r)\}\big].
  $$
  This uses the two extreme chords of $Q$ and also holds for an empty interval since $0<m<W$. The single peak falls short of $L$ by at least $7H/(8w^2)$.
* It remains that $sw=ru$ with neither edge horizontal. Map the vertices in increasing order of height. The vertical coordinate of the affine map is $Uy$ up to translation. If the two middle vertices lie on the same side of their respective bottom-to-top chords, its determinant is positive. One eigenvalue is $U>0$ and the other is the determinant divided by $U$. The earlier positive-real-spectrum theorem proves (1) directly, with the collinear case already available. Positive homotheties also satisfy (1) by Pick or the formula for dilates. [Vertex correspondence theorem](triangle-fixed-points.md#a-triangle-containing-all-feasible-shifts) · [Homothetic translation count](erosion-fan.md#pick-and-the-mixed-area-matrix)
* If the two middle vertices lie on opposite sides, shear the horizontal coordinate to put both extreme vertices of $P$ at $x=0$, and orient it to put the middle vertex at $x=H$. These real coordinate changes preserve horizontal lengths. Write $q_0,q_u$ for the horizontal coordinates at the two ends of $Q$ and $\bar q=(1-s/u)q_0+(s/u)q_u$. Its middle vertex is at $\bar q-K$. At shift height $m$, the two extreme vertices must both fit into horizontal intervals $[0,(1-U)H]$ of $P$. Therefore every admissible horizontal shift is at most $(1-U)H-\max(q_0,q_u)\le(1-U)H-\bar q$. The middle vertex forces the shift to be at least $K-\bar q$. It follows that
  $$
     \ell_m\le\max(0,(1-U)H-K),\qquad L-\ell_m\ge\min(UH,L).
  $$

Each displayed gain is at least $T/(256w^4)$, using $H=T/w$ and $w\ge2$. A shortfall at an interior index is counted twice in $S$. This proves (5). Under the theorem's hypothesis its right side is at least $4w\ge2(W+1)+2$. Inequality (2) and $a+b\ge B_h$ now give (1).

For finiteness at width at most $w$, uncovered pairs have $T<1024w^5$. There are finitely many lattice triangles of bounded doubled area up to lattice equivalence, by the Hermite normal form of the matrix of two edge vectors. Each such $P$ contains just finitely many triples of lattice sites.

## A family outside all six fixed-point estimates

In horizontal coordinates take $P$ with vertices $(0,0),(-1,14),(-13,27)$ and $Q$ with vertices $(0,9),(-1,7),(5,0)$. Stretch both horizontally by any positive integer $d$, then fill the resulting triangles in the integer lattice. Their doubled areas are $155d,19d$ and $W=18$. Testing the three vertex intervals on each integer line gives $\sum_j\ell_j=(13472/2457)d$. Consequently (2) and $a+b\ge6$ give $2e+2-a-b<11d+34$, while $(\sqrt T-\sqrt t)^2=(174-2\sqrt{2945})d>64d$. The sign follows at every scale.

The six doubled areas of the vertex-correspondence triangles are $102,115,119,146,160,288$ times $d$. The input triangles have no parallel sides. The boundary lengths of both inputs and of each correspondence triangle total at most $144$, since every edge has nonzero vertical displacement and a triangle's total absolute vertical displacement is twice its width. Here the three widths are at most $27,9,36$. The six right sides of the [fixed-point triangle estimate](triangle-fixed-points.md#a-triangle-containing-all-feasible-shifts) are therefore at least $102d-136$, exceeding the true target, which is less than $66d$, for $d\ge4$. Counting the actual translation intervals gives the conclusion where these six estimates all fall short.

## Limits of possible exceptions

Normalize each $P$ to the fixed unit coordinate triangle $\Delta$ by a real affine map and put $Q$ inside by a lattice translation. In this chart the ambient lattice $\Gamma$ contains $\mathbb Z^2$ and has covolume $1/T$. For any sequence failing (1) with $T\to\infty$, the lattice width tends to infinity by the theorem. The shortest nonzero Euclidean length $d$ in $\Gamma^*$ tends to infinity too, since width in the direction of a dual vector $v$ is at most $\operatorname{diam}(\Delta)|v|$ and a shortest vector is primitive. A centered fundamental cell of $\Gamma$ lies in the disk of radius $2/(\sqrt3 d)$. Indeed take the shortest dual vector, complete it to a basis, and subtract multiples to reduce the parallel component of the second basis vector to at most $d/2$ in absolute value. Its perpendicular component is then at least $\sqrt3 d/2$. Each of the two primal basis vectors has length at most $2/(\sqrt3 d)$.

Pass to any Hausdorff limit $Q_\infty\subseteq\Delta$, which exists along a subsequence by compactness of the vertex triples. In a fixed common translation convention, let $K_j=\Delta\ominus Q_j$ be the actual real erosion. Any limit point of translations in the $K_j$ belongs to $K_\infty=\Delta\ominus Q_\infty$. The union of the fundamental cells at its $e_j$ feasible lattice translations therefore lies in a neighborhood of $K_\infty$ of radius tending to zero, by compactness and the cell estimate. Thus $\limsup e_j/T_j\le\operatorname{area}(K_\infty)$. Failure of (1), dropping the nonnegative term $a+b-2$, gives
$$
   (1-\sqrt{2\operatorname{area}Q_\infty})^2
               \le 2\operatorname{area}(K_\infty).
$$
The reverse inequality follows from $K_\infty+Q_\infty\subseteq\Delta$ and continuous Brunn–Minkowski. For a full-dimensional $Q_\infty$, equality requires it to be a positive homothet of $\Delta$. Indeed every positive-area erosion of a triangle is itself a translate of a positive homothet of it, by its three defining facet inequalities, and equality forces the two summands to be homothetic. If the erosion has zero area, equality forces $Q_\infty=\Delta$. A nontrivial limiting segment is impossible, since equality would give $K_\infty$ the full area of $\Delta$, and adding a segment strictly increases that area. A singleton limit is allowed.

It follows in particular that for any fixed pair of nonhomothetic lattice triangles all but finitely many finite-index refinements of their common lattice satisfy (1). The simultaneous normalization then leaves a single full-dimensional, nonhomothetic limit candidate, which the preceding argument excludes. These restrictions leave increasing widths and approach to positive homothety or collapse as possible regimes for failure of the sufficient translation test. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Exact lattice-interval replay](../../checks/planar-triangulation/triangle_erosion_width.py)
