# Fixed points and collinear translations for two filled lattice triangles

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let $A=P\cap\Lambda$, $B=Q\cap\Lambda$ for nondegenerate triangles in the same planar lattice, normalized to have unit cell area one. In the proper containment case orient the inputs so that $Q$ admits a lattice translate in $P$. Write $E=\{z\in\Lambda:Q+z\subseteq P\}$. The original triangulation inequality holds in each of the following circumstances, without any requirement of common side directions:

* $E$ is collinear (a singleton is allowed).
* Some orientation-preserving affine bijection of the three vertices of $P$ to those of $Q$ has two positive real eigenvalues in its linear part, with repetition allowed.
* The arithmetic test (5) below holds. It covers a band of nonreal conjugate eigenvalues and can be tested directly with integer determinants.

In the second case every nonhomothetic pair satisfies the strict inequality. In coordinates in which $P$ is equilateral, a ratio at least $7+4\sqrt3$ between the singular values of an orientation-preserving vertex bijection suffices. This change of coordinates is used only for the eigenvalue test. Comparable, smaller-distortion triangles with a two-dimensional set of translations can remain outside the criteria. [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Distinct common-ray triangulation argument](triangles-common-rays.md)

## Reduction to counting translations

Put $T=2\operatorname{area}P$, $t=2\operatorname{area}Q$, let $a,b$ be their boundary lattice counts, and $e=|E|$. By the [two-curve interpolation bound](cross-sections.md#two-general-curves-on-the-torus), the cardinal mixed gain $|A+B|-|A|-|B|+1$ is at least $\min(M,F)$, where $M=\operatorname{area}(P+Q)-\operatorname{area}P-\operatorname{area}Q\ge\sqrt{Tt}$ and $F=|A|+|B|-3-e$. The reverse erosion is empty under proper containment. The boundary of the geometric sum is full, and its lattice length is $a+b$. Hence the original inequality is exactly the assertion that this mixed gain is at least $\sqrt{Tt}$. Pick gives the sufficient test

$$
                  2e+2-a-b\ \le\ (\sqrt T-\sqrt t)^2.            \tag{1}
$$

A strict bound in (1) gives $F>\sqrt{Tt}$; also $M>\sqrt{Tt}$ unless the inputs are positively homothetic. If neither input contains a lattice translate of the other the same interpolation bound already proves the sign. Positively homothetic lattice triangles have a common lattice polygon of which they are integer dilates after translation; unimodular triangulation gives exact addition and equality. Equal-area nested triangles are translates.

## Collinear shifts

For a singleton (1) holds strictly as $a+b\ge6$. Otherwise all lattice points of the real erosion on their common line form a consecutive segment of $k+1$ points in a primitive direction $v$. Translate $Q$ to make these shifts $0,v,\ldots,kv$. Choose unimodular coordinates in which $v$ is vertical. Let $w,u$ be the respective horizontal widths of $P,Q$ and $H,K$ the greatest lengths of their vertical sections. For a triangle its length profile is a tent, with its peak at the middle vertex height in the projection, or at an end if there is a vertical edge. Thus $T=wH$, $t=uK$. The containment $Q+[0,k]v\subseteq P$ implies $H\ge K+k$. The elementary inequality

$$
 (\sqrt{wH}-\sqrt{uK})^2\ge(w-u)(H-K)
$$

follows by subtracting the right side to get $(\sqrt{uH}-\sqrt{wK})^2$. If $w-u\ge2$, this gives at least $2k>2e+2-a-b$. If $w-u=1$, the integer projection intervals share an endpoint, so $P$ has on that extreme line a vertical edge of lattice length at least $k$. Therefore $a\ge k+2$ and (1) holds strictly again. If $w=u$, the two ends would each support a vertical segment of length $k>0$ in $P$, impossible for a triangle. This completes the collinear case. The same proof starting with any two shifts $k$ primitive steps apart gives the lower bound $(w-u)k$ on the right of (1) even when the whole erosion is two-dimensional.

## A triangle containing all feasible shifts

Assume $E$ is noncollinear. Its convex hull contains a ball of positive radius in the real erosion; the center gives a translate of $Q$ strictly inside $P$. Fix a correspondence of vertices and write $p_i\mapsto q_i=Lp_i+c$. The difference body $P-P$ is a centrally symmetric convex body containing zero in its interior. Since $Q$ has a strict translate, $L(P-P)=Q-Q\subset\operatorname{int}(P-P)$. By compactness the induced operator norm in its gauge is strictly less than one, so the spectral radius is less than one. This holds for every correspondence. Define the full integral triangle

$$
                 D=\operatorname{conv}\{p_i-q_i: i=0,1,2\}
                   =(I-L)P-c .                                    \tag{2}
$$

For any $z\in E$, the map $p\mapsto Lp+c+z$ sends $P$ into itself. Its unique fixed point belongs to $P$, by iteration of the contraction on the closed triangle (equivalently by Brouwer). Thus $z\in D$. If $z$ lies in the relative interior of an edge of $D$, its fixed point lies in the relative interior of the corresponding edge $p_i p_j$. That point is a strict convex combination of $q_i+z$ and $q_j+z$, both in $P$. The supporting line forces both onto the edge; hence their side is parallel to $p_i p_j$.

For a nonhomothetic pair, at most two vertices of $D$ are feasible. If all three were feasible then $Q+D\subseteq P$ and the three corresponding sums $q_i+(p_i-q_i)=p_i$ give equality. The edge normals of a Minkowski sum of polygons are the union of their normals. Thus the full-dimensional triangle $Q$ has precisely the three edge normals of the triangle $P$, making them positively homothetic.

Let $J$ index parallel corresponding edges, and let $p_j',q_j',d_j$ be the respective primitive lattice lengths of the three corresponding edges in $P,Q,D$. Write $b_D=\sum d_j$ and $T_D=2\operatorname{area}D=T\det(I-L)$. The determinant is positive since the spectral radius is less than one. All feasible lattice sites are either strictly inside $D$, are among at most two vertices, or lie in the interiors of edges in $J$. Pick therefore gives

$$
             2e+2-a-b\ \le\ T_D-b_D+8-a-b+2\sum_{j\in J}(d_j-1). \tag{3}
$$

If $L$ has positive real eigenvalues, then on every aligned edge the oriented side of $Q$ is a positive scalar multiple less than one of the corresponding side of $P$. Thus $d_j=p'_j-q'_j$ there. In (3) each aligned index contributes $p'_j+q'_j-d_j+2\ge4$ to the amount subtracted from $T_D+8$; each other contributes $p'_j+q'_j+d_j\ge3$. Consequently

$$
 2e+2-a-b\le T_D-1-|J|,\qquad
 T_D=T(1-\lambda_1)(1-\lambda_2)\le (\sqrt T-\sqrt t)^2,        \tag{4}
$$

using $\lambda_1+\lambda_2\ge2\sqrt{\lambda_1\lambda_2}$ and $t=T\lambda_1\lambda_2$. This proves strictness for nonhomothetic inputs, including a repeated positive eigenvalue with a nontrivial Jordan block.

For any correspondence (3) is an exact, finite sufficient test when its right side is at most $(\sqrt T-\sqrt t)^2$. In particular, if $L$ has a nonreal pair $\rho e^{\pm i\theta}$, then $J$ is empty and $\rho=\sqrt{t/T}$. The condition simplifies to

$$
                 2\sqrt{Tt}\,(1-\cos\theta)\le a+b+b_D-8.         \tag{5}
$$

Equivalently $2\sqrt{Tt}\le T\operatorname{tr}L+a+b+b_D-8$, which can be tested by positivity and squaring. Oriented areas give $T\operatorname{tr}L=T+T\det L-T_D$ without numerical eigenvalues.

## Relative shape distortion and limits

Send $P$ to an equilateral triangle by an invertible real affine map, simultaneously transforming the other input. The three orientation-preserving correspondences differ by precomposition with a rotation through $0,120$ or $240$ degrees about the first triangle's center. If $\sigma_1\ge\sigma_2>0$ are the singular values of one such linear part, write its singular value decomposition with proper rotations on both sides. By the cyclic trace identity, the three traces are $(\sigma_1+\sigma_2)\cos(\phi+2\pi j/3)$, $j=0,1,2$. One cosine is at least $1/2$. Thus a trace at least $2\sqrt{\sigma_1\sigma_2}$ exists whenever $\sigma_1/\sigma_2\ge(2+\sqrt3)^2=7+4\sqrt3$. Its eigenvalues are then positive real. Eigenvalues, including those of the selected correspondence, are unchanged by conjugating back to the original lattice chart.

For example, take $P$ with vertices $(0,0),(12,-1),(-1,17)$ and $Q$ with vertices $(0,0),(6,0),(2,8)$ in the displayed correspondence. Here $T=203,t=48$ and $T\operatorname{tr}L=200>2\sqrt{203\cdot48}$. The triangles have no parallel sides; there are 13 noncollinear feasible shifts and the full lattice sum misses exactly $(0,16)$. The positive-spectrum argument proves the strict sign despite this missing site.

The six containing triangles alone need not certify all pairs by (3). For example take the triangles $P_0=\operatorname{conv}\{(0,0),(12,0),(0,12)\}$ and $Q_0=\operatorname{conv}\{(0,0),(-4,1),(1,-5)\}$. A translate by $(5,6)$ places $Q_0$ strictly inside $P_0$. They have no parallel sides. At scale $n$ on both inputs, their doubled areas are $144n^2,19n^2$. The six doubled areas of $D$ are $101,103,115,125,149,271$ times $n^2$, each strictly greater than $n^2(12-\sqrt{19})^2$. At unit scale $a=36,b=3,b_D=3$ for each correspondence. Hence the least right side of (3) is $101n^2-42n+8$, which exceeds $(163-24\sqrt{19})n^2$ for every integer $n\ge1$. Indeed the difference exceeds $34n^2-42n+8=(n-1)(34n-8)$ since $\sqrt{19}>4$. All six sufficient estimates therefore fail at every positive scale. The actual sign holds here since the first input's horizontal hull slices have integral endpoints. This demonstrates a limitation of counting lattice sites of each fixed-point triangle separately. It supplies no counterexample to (1) using the actual $e$, nor to the source conjecture. [Integral-slice theorem](integral-slice-equality.md)

Counting horizontal sections of the actual erosion proves the translation inequality for every smaller triangle once the larger triangle has doubled area at least $1024$ times the fifth power of its lattice width. [Width cutoff and limiting shapes](triangle-erosion-width.md)

[Exact replay using lattice shifts, vertex correspondences and actual sumsets](../../checks/planar-triangulation/triangle_fixed_points.py)
