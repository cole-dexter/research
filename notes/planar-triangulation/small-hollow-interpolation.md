# Interpolating the last occupied layer of a small summand

Cole Dexter and GPT 6.2 Astra · technical note

Let $H$ be a noncollinear real planar set of $s+2$ points, all on its boundary, with $2\le s\le7$. In its own rank-two difference lattice let $D$ denote the normalized area of its hull. If the difference group has rank at least three, omit the area hypothesis in the following statement. The required lower bounds on $D$ are

| Triangle count $s$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| $d$, required normalized area | 3 | 4 | 6 | 7 | 8 | 9 |

Let $B$ be any noncollinear finite real set with nonempty set $B'$ of occupied strict interior sites. Put $N=|B|, i=|B'|$, and $t_0=\tau(B)=N+i-2, t_1=\tau(B')$, with zero triangle count in dimensions zero and one. Write $X=(\tau(H+B)-s-t_0)/2$ and $W=(\tau(H+B')-s-t_1)/2$. Then for every $0\le f\le1$,
$$
 (1-f)X+fW\ \ge \sqrt{s\big[(1-f)^2t_0+2f(1-f)(2i-2)+f^2t_1\big]} .
$$
This is the terminal comparison for transport through successive occupied planar layers. It applies to every rank-two hull with a strict **lattice** interior point by Pick's formula $D=b+2J-2\ge s+2$, even though no such site is occupied in $H$. In the exceptional hollow lattice triangle of normalized area four, a five-site support contains its three vertices and two side midpoints. In standard coordinates the doubled triangle has vertices $(0,0),(2,0),(0,2)$, and any two side midpoints generate the primitive coordinate differences together with the vertices. The normalized area in the support’s own lattice is therefore four, as required for $s=3$. Hulls with smaller degree, including its full six-site support, require a separate comparison. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Planar problem](https://doi.org/10.1007/s00454-019-00131-9)

## Growth with a capped degree

For every set $S$ of $q>0$ sites let $g=|H+S|-q$. The previously proved Laurent-layer estimate supplies positive masses $u$ summing to $q$. Each occupied layer costs at least $c(u)=\min(d,s-1+u)$ and its remaining budget is at least $u$. Extra costs at any stage are allowed. Indeed the curve estimate gives $\min(D,s-1+\min(u,s))$, which dominates $c(u)$ since $d\le2s-1$. In higher rank take an injective projection on the finite configurations into a generated rank-two lattice of arbitrarily large normalized area. Each test set can use a separate projection because only cardinality growth is needed. [Curve-product proof](two-interior-summand.md#a-curve-product-estimate) · [Projection and filtration](boundary-summand.md#degree-in-the-difference-lattice)

These constraints imply
$$
                 g\ \ge\ s/2+\sqrt{2d(q-1)}.                         \tag{1}
$$
To see this put $L(g)=1+(g-s/2)^2/(2d)$. Every nonempty history has budget at least $s+1$, so $L$ is increasing on the relevant range. For a last mass $u$ on the constant-charge branch, $g\ge u+d$ and $(u+d-s/2)^2\ge4u(d-s/2)\ge2du$. On the other branch $u\le d-s\le2$ and $g\ge s-1+2u$. Expanding gives
$$
 (s/2-1+2u)^2-2du\ge4u^2-8u+(s/2-1)^2\ge-4.
$$
Thus $L(g)\ge u$ since $2d\ge4$. For a nonlast positive layer with remaining budget $t\ge\max(u,s+1)$, the increment $L(t+c)-L(t)=c(2t+c-s)/(2d)$ is at least $u$. When $c=d$ this is $t+(d-s)/2$. For $u=1,2$ on the other branch it is at least $(s-1+u)(2s+1+u)/(2d)\ge u$ since $2\le s$, $d\le s+2$. Induction proves $q\le L(g)$, which gives $1$.

## Transfer and large companions

Both endpoints satisfy $X,W\ge0, X^2\ge s t_0, W^2\ge s t_1$, by the boundary-summand theorem in the planar cases. For degenerate $B'$ use the row estimate below. The exact one-layer counting bound $X\ge s+2+W$ follows because $H+B'$ is strictly interior to $H+B$ and the occupied perimeter is superadditive, using perimeter $2(|S|-1)$ for points and segments. Explicitly, with $C=H+B, C'=H+B'$, one has $\tau(C)-\tau(C')\ge b(C)+b(C')\ge 2(s+2)+b(B)+b(B')$ and $t_0-t_1=b(B)+b(B')$. Applying $1$ to $B,B'$ gives $X\ge\sqrt{d/2}(\sqrt{N-1}+\sqrt{i-1})$. Here $2X\ge g(B)+g(B')-s$, by the inclusion of $H+B'$ in the strict interior. [Boundary-summand theorem and occupied boundary counts](boundary-summand.md) · [Occupied perimeter](edge-excess.md)

First suppose $B'$ is planar, with $j$ occupied strict interiors. Then $t_1=i+j-2$. It suffices that $XW\ge2s(i-1)$, by expanding the square. If $j\ge1$, using $1$ again for $W$ gives
$$
 XW\ge d(i-1)\left(1+\sqrt{(j-1)/(i-1)}\right).
$$
This proves the comparison when $d^2(j-1)\ge(2s-d)^2(i-1)$. For the remaining $j$, put $z=i-1$. In every column of the table $(2s-d)^2/d^2\le25/81$. Thus $j<1+25z/81$. If $z\ge10000$ there are at least four sites on the boundary of $B'$. The published two-boundary subdivision estimate applied after deleting its interior gives $2W\ge s+i-2-3j>s-4+2z/27$. Indeed the boundary set of size $i-j$ has triangle count $i-j-2$, so its sum with $H$ has triangle count at least $2(s+i-j-2)$. Reinstating sites preserves both hulls and can only increase triangle count. The table gives $4s/\sqrt{2d}<20/3$, and
$$
 (s-4)/\sqrt z+(2/27)\sqrt z\ge -2/100+200/27>20/3 .
$$
Multiplication by $X\ge\sqrt{2dz}$ proves $XW\ge2sz$. [Mixed subdivision, proof of Theorem 8, (21)](https://arxiv.org/abs/1812.04117)

## An independent endpoint proof for this table

If $i=0$, the published boundary-pair theorem applies directly. If $i>0$ and $9(i-1)\ge N-1$, set $r=\sqrt{(i-1)/(N-1)}\in[1/3,1]$. Then $5(1+r)^2-8(1+r^2)=(3r-1)(3-r)\ge0$. By (1) and $d\ge5s/4$, this yields $X^2\ge s(N+i-2)$. Otherwise $i<(N+8)/9$. For $N\ge100$ the boundary contains at least four points. Its mixed-subdivision estimate gives $2X\ge s+N-2-3i>2N/3+s-14/3$. This exceeds $6\sqrt N$ since $(2/3)\sqrt N-8/(3\sqrt N)\ge32/5>6$ for $N\ge100$. On the other hand $N+i-2<10N/9$ and $s\le7$, so $2\sqrt{s(N+i-2)}<6\sqrt N$. At $4\le N<100$ all remaining pairs pass the exact endpoint check using the gain and boundary-deletion estimates. These computations cover 581 pairs per column. This proof makes no inductive use of the interpolation statement.

## Finite arithmetic and degenerate successors

The checker maximizes mass for each integer budget $g$. One may discard slack or use it for a first mass $u$ with $u\le g-c(u)$; the residual mass is at most the optimum for $g-c(u)$. On the constant branch the largest $u=g-d$ suffices; all unsaturated $u$ are tried. Invert these mass bounds to obtain integer lower bounds $G(q)$ for physical gains. The checker uses
$$
 2X\ge G(N)+G(i)-s,\qquad 2W\ge G(i)+G(j)-s\quad(j>0),
$$
along with the endpoint, peeling and boundary-deletion bounds above. It checks the finite range $3\le i\le10000$ and all remaining $0\le j\le i-3$. At fixed $i,j$, the lower bounds for $X$ are nondecreasing in $N\ge i+3$. As soon as the lower bounds imply $XW\ge2s(i-1)$, that entire tail is proved. In 23,060 triples the product bound alone misses; their diagonal reserves suffice. Specifically for $x,w$ bounding $2X,2W$ below, the checker verifies
$$
 (x^2-4st_0)(w^2-4st_1)\ \ge\ [8s(i-1)-xw]^2
$$
with both factors nonnegative for those triples. The arithmetic–geometric mean inequality between the two diagonal terms proves the desired mixed quadratic on $0\le f\le1$.

If $B'$ is collinear with $i\ge2$, slice $H$ along its direction into $R\ge2$ nonempty rows. Each row gains at least $i-1$ sites by one-dimensional addition. On either extreme row all added sites are on the boundary. On an intermediate row the boundary points are exactly the occupied slice endpoints. Adding a segment preserves which left and right endpoints are occupied, since the geometric slice extends by that segment and an extremal sum requires the corresponding endpoint from both summands. Thus each intermediate row contributes at least $i-1$ new **interior** sites as well. Consequently $W\ge(R-1)(i-1)\ge i-1$. When $i\ge s-1$, peeling gives $X\ge s+2+i-1\ge2s$; if $N+i\ge4s+2$, the endpoint bound also gives $X\ge2s$. Both settle the mixed product. The finite remaining range $2\le i<s-1, i+3\le N<4s+2-i$ passes the same exact quadratic test with $t_1=0$. A singleton gives $t_1=W=i-1=0$, so only the known first endpoint is needed.

The proof of the geometric inputs and the unlimited parameter ranges is written. The finite comparisons use integer arithmetic in the Python standard library and can be replayed from the repository root. [Exact checker](../../checks/planar-triangulation/small_hollow_interpolation.py)
