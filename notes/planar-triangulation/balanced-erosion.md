# A growing cardinality window for saturated planar summands

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let A and B consist of all lattice sites of full-dimensional polygons P and Q in a common lattice. Set n=|A|, m=|B|, δ=n−m≥0, T=2 area(P) and t=2 area(Q), with lattice cell area one. Pick's theorem gives T=τ(A) and t=τ(B). Then

$$
                  27t\ge 2(\delta+4)^3
       \quad\Longrightarrow\quad
                  \sqrt{\tau(A+B)}\ge\sqrt T+\sqrt t.             \tag{1}
$$

Thus the allowed cardinality difference grows at least as fast as the cube root of the smaller area. Below we give an infinite family in which the sufficient erosion inequality fails at that same order of growth. We also prove the original triangulation inequality for this entire family by showing that its sumset is saturated. The constant in (1) need not be sharp.

## The window

A lattice translate of P can lie properly inside Q only when m>n, by saturation. If n=m and either lattice containment holds, the inputs are translates and the original common-hull theorem applies. If neither contains a lattice translate of the other, the existing interpolation result proves the assertion. We may therefore assume δ>0 and that the set E of all lattice shifts z satisfying Q+z⊂P is nonempty. The areas then satisfy T>t. The existing strict-containment theorem proves the assertion unless some real translate of Q lies in the strict interior of P. Put e=|E| and let a,b be the lattice boundary counts of P,Q. The two-curve interpolation estimate proves the source inequality whenever

$$
                      n+m-3-e\ge\sqrt{Tt}.                       \tag{2}
$$

[Interpolation for full lattice polygons](cross-sections.md#two-general-curves-on-the-torus) · [Real strict-containment reduction](strict-containment.md) · [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9)

Suppose (2) fails. By Pick, (T+t)/2=n+m−2−(a+b)/2. The arithmetic mean bounds the geometric mean, so

$$
                      a+b<2e+2.
$$

In particular e≥3. If E contains a noncollinear triple U, then B+U⊂A. The published three-site theorem gives τ(B+U)≥t+1+2√t. The boundary count of B+U is at least b+3 by the one-dimensional sum bound on each exposed face. Hence τ(B+U)≤t+2(|B+U|−m)−3, and δ≥2+√t. This contradicts (1)'s hypothesis since $(\delta-2)^2<2(\delta+4)^3/27$ for δ≥2; after multiplication by 27 the positive difference is $2\delta^3-3\delta^2+204\delta+20$. [Böröczky, Matolcsi, Ruzsa, Santos and Serra, Theorem 7](https://arxiv.org/abs/1812.04117)

It remains to treat collinear E. The real set of feasible translations is convex, so these lattice sites form a full interval of k+1 consecutive shifts, k=e−1≥2, in a primitive lattice direction v. Absorb the first shift into Q. Write w for the integer width of Q in the primitive normal direction perpendicular to v and z=w+1. Set R=Q+[0,k]v. It is a lattice polygon in P of doubled area t+2kw and boundary count b+2k: the area increment is base times transverse width, and the new or lengthened opposing edges add 2k lattice units. Pick gives δ≥kz. In addition,

$$
        T-2\operatorname{area}R
         = 2\delta+b-a-2kw \le 2\delta-2kz+4k-3,                \tag{3}
$$

since a+b≤2k+3 and a≥3.

Strict real containment implies that P is wider than Q in every direction. Therefore some lattice vertex p of P lies at least one layer beyond the projection interval of R in the chosen transverse direction. Let d≥1 be the number of layers from p to the near end; the far end is d+w layers away. Inside $C=\operatorname{conv}(p,R)$ consider the homothetic copy $p+\frac{d}{d+w}(C-p)$. This copy lies on the p side of the near supporting line of R and has disjoint interior from R. Its area is at least area(C)/z². Since C⊂P, the area comparison gives

$$
              t+2kw\le (z^2-1)(T-2\operatorname{area}R).
$$

Combining with (3), and observing that the area difference is nonnegative, yields $t<2z^2(\delta+2k-kz)$. The cubic in z has maximum $8(\delta+2k)^3/(27k^2)$ for z≥0. On $2\le k\le\delta/2$ this upper bound decreases as k increases: its logarithmic derivative has the sign of k−δ. Thus $t<2(\delta+4)^3/27$, proving (1).

## A strict failure of the erosion inequality

For each odd integer N≥25, take the following vertices in cyclic order:

$$
\begin{aligned}
 P_N&=\operatorname{conv}\{(0,0),(2N,1),(N,N^2+2)\},\\
 Q_N&=\operatorname{conv}\{(1,1),(2N-1,2),(2N-2,2N-2),
                         (N,N^2-1),(2,2N-3)\}.
\end{aligned}
$$

Both lists describe strictly convex polygons. On the upper boundary of Q from left to right, the slopes are $2N-4$, $N+2/(N-2)$, $-N-1/(N-2)$ and $4-2N$, in strictly decreasing order. Its lower boundary joins the first two displayed vertices. The analogous upper slopes of P are $N+2/N$ and $-N-1/N$. Every edge is primitive. In particular the two central upper edges of Q have horizontal length N−2 and vertical lengths $N(N-2)+2$ and $N(N-2)+1$; oddness gives the required gcds. The shoelace and Pick formulas give

$$
 a=3,\quad b=5,\quad T=2N^3+3N,\quad t=2N^3-17N+18,
 \qquad \delta=10(N-1).
$$

The feasible lattice translations are exactly $(0,r)$ for $0\le r\le3$. For these shifts, checking the five vertices against P's three supporting lines gives containment (and puts Q strictly inside P for r=0). Conversely, all lattice translates must have vertical displacement r≥−1 since Q has minimum ordinate one. A nonzero horizontal shift moves Q's highest vertex to a column where P's maximum height is at most $N^2+2-N$; this would require $r\le3-N<-1$. With zero horizontal displacement, Q's left vertex must remain above P's positive lower edge ordinate at x=1, forcing r≥0, while the top forces r≤3. Therefore e=4. Writing $L=n+m-3-e$, we get

$$
 L=(T+t)/2-1=2N^3-7N+8,\qquad
 L^2-Tt=-4N^3+100N^2-166N+64<0 .
$$

The first two terms have nonpositive sum for N≥25. As N grows through odd values, $\delta/t^{1/3}\to10/2^{1/3}$. At N=31, the two lattice counts are 29,840 and 29,540, the erosion bound has L=59,373, and $L^2-Tt=-28,146$.

## The actual sum in this family

Every integer column of each polygon has a nonempty interval of lattice ordinates. Indeed in the interiors of their projection intervals the upper profiles are concave and at the first and last inner integer columns already exceed the rounded lower profile. The extreme columns contain their respective vertices. The least lattice ordinate of P is 0 at column 0 and 1 at every other integer column. The corresponding minimum of Q is 1 at column 1 and 2 everywhere else.

Fix an integer total column X. The continuous lower and upper profiles of P+Q are respectively the minimum and maximum of the corresponding sums of input profiles over all real column splits. The profiles are piecewise affine with integral breakpoints. Each extremum is attained at a split with a vertex of one input, including an extreme column when the optimum is attained at an endpoint of the split interval. At that split both column indices are integers and the vertex ordinate is an integer. Thus the rounded extremum is attained by a pair of lattice points, using the nonempty lattice interval in the other column.

Each integer split contributes an interval of lattice sums. For X>1 all these intervals start at 2 or 3, so their union has no gaps. At X=1 the split is unique. Every lattice site of P+Q is therefore represented. Pick and continuous Brunn–Minkowski imply the original inequality on the whole family.

The [exact checker](../../checks/planar-triangulation/balanced_erosion.py) directly enumerates the translations by testing the facet inequalities and builds the entire actual sum one integer column at a time for odd N from 5 through 101. It compares with the geometric sum polygon and verifies the polynomial identities, including the first failing odd parameter. The infinite statements above use the written proof.
