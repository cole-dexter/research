# Interpolation at any two-row terminal layer

**Cole Dexter and GPT 6.2 Astra · technical note.**

Let the finite planar set $H$ be supported on two parallel lines, both occupied. Let $B$ be any finite planar set with nonempty strict interior support $B'$. Write $t=\tau(H)=|H|-2$, $v_0=X(H,B)$, $v_1=X(H,B')$, $T_0=\tau(B)$, $T_1=\tau(B')$ and $I=|B'|$. Here $X(P,Q)=(\tau(P+Q)-\tau(P)-\tau(Q))/2$. A nonempty point or collinear support has triangle count zero. For every $0\le f\le1$,
$$
 t\big[(1-f)^2T_0+2f(1-f)(2I-2)+f^2T_1\big]
 \ \le\ \big[(1-f)v_0+fv_1\big]^2.                                      \tag{1}
$$
All coordinates are real. Occupied rows may have arbitrary heights and arbitrary missing sites. This settles the terminal interpolation required by convex-layer transport whenever its first terminal contact occurs at a two-row summand. [Transport and the remaining terminal condition](convex-layer-transport.md)

## Two estimates for an arbitrary companion

Choose the direction of $H$'s two rows. Let $p,q$ be their cardinalities minus one, in increasing order of height, and put $w=(p+q)/2=t/2$. When a planar set $S$ occupies $s+1$ rows, set $v=X(H,S)$ and $u_j=|S_j|-1$ for $j=0,\ldots,s$. The monotone path that changes from the lower to the upper $H$ row at $S_j$ gives
$$
            v\ \ge\ u_j+jp+(s-j)q.                                         \tag{2}
$$
Indeed, the path visits every $S$ row and visits row $j$ twice. Its weighted widths give the two input triangle counts and twice the right side. Any missing hull endpoint in an intermediate $S$ row is charged by the extra mark or extra site on the same side in the corresponding sum row. The two-row support has no intermediate rows. The directional inequality from averaging these paths, with half endpoint weights as in the cited proof, is
$$
                    \tau(S)\le 2s(v-ws).                                    \tag{3}
$$
By applying (2) at $j=0,s$, the two extreme row widths have sum at most $2v-2ws$. The other $s-1$ rows have at most two occupied boundary points each. Thus $b(S)\le 2v-2ws+2s$. [Row paths, marked endpoints and directional estimate](../arxiv-1812.04117.md#a-sufficient-geometric-condition)

The cost of removing a layer gives $v_0\ge v_1+b(H)=v_1+2w+2$. This uses the actual interior support, including when its hull is lower-dimensional. [One-layer identity](convex-layer-transport.md#the-cost-of-removing-one-layer)

## A planar inner support, with at least four points in the terminal summand

Write $r+1$ and $n+1$ for the numbers of occupied rows of $B,B'$ respectively. Both extreme $B$ rows are disjoint from $B'$, so $r\ge n+2$. Set
$$
 m=I/(n+1)-1,\qquad R=n+2,\qquad W_1=v_1-wn,\qquad W_0=v_0-wR .
$$
Averaging (2) uniformly over all rows of $B'$ gives $W_1\ge m$, independently of how the widths of the two $H$ rows differ. The one-layer inequality gives $W_0\ge W_1+2$. From (3) at the inner endpoint we get $T_1\le 2nW_1$. The essential outer estimate uses $R$, which may be strictly smaller than the actual $r$:
$$
                         T_0\le 2R W_0.                                     \tag{4}
$$
Indeed $T_0=2I-2+b(B)\le 2I-2+2v_0-2wr+2r$. Subtracting this upper bound from $2RW_0$ and dividing by two gives the exact expression
$$
           (n+1)[v_0-(m+wR+2)] +(w-1)(r-R).
$$
Both terms are nonnegative, since $|H|\ge4$ gives $w\ge1$. For the middle coefficient,
$$
 R W_1+n W_0\ge (n+2)m+n(m+2)=2I-2.
$$
Writing $u=1-f$, these three estimates bound the area polynomial in (1) by $2(uR+fn)(uW_0+fW_1)$. The gain $uv_0+fv_1$ is $w(uR+fn)+(uW_0+fW_1)$. Squaring and taking the difference leaves the square of $w(uR+fn)-(uW_0+fW_1)$, which proves (1).

## A triangle

Suppose $H$ consists of three points and $B'$ is planar. Take two points as the lower $H$ row and its apex as the upper row. Formula (2) gives $|B'_j|\le v_1+1-j$. In particular $n\le v_1$. Summing this estimate yields
$$
  2I\le (n+1)(2v_1+2-n)\le (v_1+1)(v_1+2),
$$
where the last difference equals $(v_1-n)(v_1-n+1)$. Since $t=1$ and $v_0\ge v_1+3$, this implies the full middle coefficient $2I-2\le v_0v_1$. Equation (3) and the arithmetic–geometric mean calculation give $v_i^2\ge T_i$ at both endpoints. More explicitly, (3) gives $v^2-t\tau(S)\ge(v-2ws)^2$. The three coefficients prove (1).

## A point or segment as inner support

Suppose $B'$ lies on a line and has $I$ sites. If $I\ge2$, slice $H$ parallel to that line. Each occupied row of $H$ gains at least $I-1$ sites after addition, by one-dimensional ordered addition. Each row's hull-slice endpoints extend by the segment endpoints, so the same sides remain occupied before and after. If there are $k+1$ occupied rows of $H$, the two extreme rows have unit weight and the intermediate rows have weight two in the triangle count. Consequently $v_1\ge k(I-1)\ge I-1$. For $I=1$ the same inequality holds by translation. Let $r+1$ be the number of rows of $B$ in the original two-row direction. Since $B$ has an occupied strict interior, $r\ge2$. By (3),
$$
 (1-f)v_0+fv_1\ge (1-f)r t/2+
                  \big[(1-f)T_0/(2r)+f(I-1)\big].
$$
Four times the product of these two nonnegative terms is at least
$t[(1-f)^2T_0+2f(1-f)(2I-2)]$, proving (1) since $T_1=0$.

## Verification and scope

Taking the filled lattice rectangles $H=[0,3]\times[0,1]$ and $B=[0,6]\times[0,3]$ gives $t=6$, $T_0=36$, $T_1=8$, $I=10$, $v_0=15$, $v_1=7$. The middle coefficient alone fails since $105<108$, yet (1) attains equality at $f=3/4$. Thus interpolation of the effective row counts is needed in the general proof. The written geometric proof uses the preexisting row and peeling estimates. Lean verifies the effective outer estimate, the cross-term estimate, the rectangle interpolation, and the triangle middle-coefficient transfer. The standalone standard-library replay computes the physical triangle counts, checks (1) at every real $f$ by the exact binary quadratic criterion for each example, and verifies a bounded family of irregular nested supports. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Lean transfer](../../proofs/planar-triangulation/TwoRowTerminal.lean) · [Physical examples and independent coefficient check](../../checks/planar-triangulation/two_row_terminal.py)
