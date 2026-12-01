# Parallel slices in the planar discrete Brunn–Minkowski conjecture

Cole Dexter and GPT 6.2 Astra (Codex). Technical note, November 30, 2026, Pacific time.

For a finite noncollinear planar set $X$, let $\tau(X)=2|X|-|X\cap\partial\operatorname{conv}X|-2$. This is the number of triangles in a triangulation using all the points. Matolcsi and Ruzsa posed the conjecture in 2009, according to Böröczky and Hoffman (2015). Conjecture 1 of the five-author paper asks whether $\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}$ for **all** finite noncollinear real planar sets. The general case remains open. [2015 paper, §1](https://doi.org/10.2140/involve.2015.8.75) · [Conjecture 1 and known cases](https://arxiv.org/abs/1812.04117) · [Official target](https://lefttosolve.com/p/arxiv-1812.04117)

**Four-point summands.** The conjecture holds whenever either summand contains exactly four points. The other may be any finite noncollinear planar set. The case of a triangle together with a strictly interior point uses a sharp cardinality estimate and a cyclic sequence of lattice layers. Its proof applies to every real configuration and requires no finite search. [Four-point theorem and proof](arxiv-1812.04117-four-point-summand.md)

## A sufficient geometric condition

Fix any common direction for parallel lines, called horizontal below. Suppose $A$ and $B$ occupy $r+1$ and $s+1$ horizontal lines, respectively. An occupied line at an intermediate height meets the hull in a closed, nondegenerate interval. Mark a side (left or right) if its interval endpoint is absent from the set. Extreme rows have no marks by convention.

**Theorem.** If no side marked in an intermediate row of $A$ is marked on the same side in an intermediate row of $B$, then
$$
\tau(A+B)\ \ge\ (1+s/r)\tau(A)+(1+r/s)\tau(B)
\ \ge\ (\sqrt{\tau(A)}+\sqrt{\tau(B)})^2 .
$$
In particular, $A$ is arbitrary whenever every intermediate occupied row of $B$ contains both endpoints of its hull slice. Row heights, spacings and the points between the endpoints may all be irregular.

Two consequences require no choice of coordinates in the statement. The conjecture holds for arbitrary $A$ when $B$ lies on two parallel lines. It also holds when $B$ consists of the four vertices of any convex quadrilateral. In the second case, slice parallel to a diagonal. The two other vertices lie on opposite sides of that line, and the diagonal is the entire middle hull slice. Both conclusions allow $A$ to have interior points. The argument also covers pairs in which neither set is an affine Cartesian product. For example, take $A=\{(0,0),(4,0),(0,5),(1,1),(1,2)\}$ and $B=\{(0,0),(3,0),(4,2),(0,3)\}$. Their hulls are a triangle and a quadrilateral with no parallel opposite edges. The sum $(4,2)$ has two representations since $(1,2)+(3,0)=(0,0)+(4,2)$.

### Proof

Let $X_i$ denote row $i$ of $X$ from bottom to top. Write $u_i=|X_i|-1$, and let $D_i$ be its set of marked sides. If $X$ has $r+1$ rows, put $T_X=(u_0+u_r)/2+\sum_{0<i<r}u_i$. The two extreme rows are entirely on the boundary. An intermediate row has precisely $2-|D_i|$ occupied boundary points. Counting in the definition of $\tau$ gives
$$
\tau(X)=2T_X+\sum_{0<i<r}|D_i|. \tag{1}
$$
This includes singleton rows, even when their only point lies in the interior.

Use $u_i,D_i$ for $A$ and $v_j,E_j$ for $B$. A path of unit up and right steps in the index rectangle from $(0,0)$ to $(r,s)$ selects strictly increasing heights in $C=A+B$, including the bottom and top. At a selected height the row contains $F=A_i+B_j$. In a line $|F|\ge u_i+v_j+1$, as seen by first increasing the first summand, then the second.

At a selected intermediate height the contribution of that row to (1) for $C$ is $2(|C_k|-1)+|D_k(C)|$. This is at least
$$
2(u_i+v_j)+|D_i\cup E_j|. \tag{2}
$$
Indeed, for each marked left side the leftmost point of $F$ lies strictly to the right of the left boundary of the hull slice of $C$. This follows by adding the two hull slices, whose interval sum is contained in that slice of $\operatorname{conv} C$. If row $C_k$ occupies the left hull endpoint, it has an additional point strictly left of $F$. Otherwise the left side itself is marked in $C_k$. Each such additional point supplies two units in (2), and a mark supplies one. The right-side argument uses points strictly right of $F$, so the same extra point cannot pay twice. At an extreme height the row width is at least $u_i+v_j$. All omitted rows have nonnegative contribution.

Let $Q$ be the sum of $u_i+v_j$ along the path, with half weight at its two endpoints. Equivalently, sum the averages of consecutive vertex values over its steps. The $i$-steps sweep each consecutive pair of $u$ values once. While $i$ stays fixed, each $j$-step contributes $u_i$. Interchanging the roles gives
$$
Q=T_A+T_B+\sum_{j\text{-steps}}u_i+\sum_{i\text{-steps}}v_j .
$$
Under the hypothesis, $|D_i\cup E_j|=|D_i|+|E_j|$ at every visited vertex. Each intermediate $i$ appears once plus the number of $j$-steps made there, and similarly for $j$. Thus (1) and (2) give a lower bound of $2Q+\sum_{(i,j)\text{ visited}}(|D_i|+|E_j|)$ for $\tau(C)$.

For clarity the average needs only $2rs$ paths. Choose offsets $a\in\{0,\ldots,s-1\}$ and $b\in\{0,\ldots,r-1\}$ independently and uniformly, as well as one of two orders for ties. Take the $r$ horizontal steps at integer times $is+a$ and the $s$ vertical steps at $jr+b$, in chronological order. For fixed $a$, as $b$ ranges over its offsets, the vertical events visit each integer time from $0$ to $rs-1$ once. The $s-1$ times strictly between adjacent horizontal steps and half of each tied endpoint give $s$ vertical events in each intermediate horizontal state, summed over $b$ and averaged over ties. Before the first step the count is $a+1/2$ and after the last it is $s-1-a+1/2$. Dividing by $r$ and averaging over $a$ gives mean $s/r$ at each intermediate state and $s/(2r)$ at either end. The mean horizontal counts are $r/s$ and $r/(2s)$ by symmetry.

It follows that $\mathbb{E}Q=(1+s/r)T_A+(1+r/s)T_B$. The marks of each intermediate row of $A$ occur $1+s/r$ times on average, and those of $B$ occur $1+r/s$ times. Applying (1) proves the first bound. The second follows from $(s/r)\tau(A)+(r/s)\tau(B)\ge 2\sqrt{\tau(A)\tau(B)}$. Rectangular grids with side lengths $m,r$ and $n,s$ attain the directional bound for every choice of positive integer side lengths.

### Where the argument stops

If the same side is marked in both rows, (2) pays once for the shared side. The required path count can demand it twice. Additional points at the same height and rows omitted by the path can cover the difference in individual configurations. Controlling that difference for arbitrary pairs remains the central unresolved step of this approach.

A second reduction helps searches. Put $C=A+B$ and $F(S)=\{x:x+S\subseteq C\}$. Set $A'=F(B)$ and $B'=F(A')$. They contain the respective original summands, have sum exactly $C$, and satisfy $A'=F(B')$ and $B'=F(A')$. These are the classical non-extendible pairs used in additive combinatorics. Finiteness follows from $F(B)\subseteq C-b$ for any $b\in B$. For finite sets, $\tau(X)=|X|+|X\cap\operatorname{int}\operatorname{conv}X|-2$ is monotone under inclusion. Any counterexample therefore extends to a counterexample of this form. This statement gives no uniqueness of the extension. [Grynkiewicz, Proposition 2.4](https://arxiv.org/abs/0710.1041)

### Earlier bounds and verification

Grynkiewicz and Serra bounded ordinary cardinalities of planar sumsets using parallel lines. Freiman, Grynkiewicz, Serra and Stanchescu proved an unweighted max-plus row inequality (Lemma 2.3). Here the extreme rows have half weight, and the marked sides account for points in the interior of a planar hull. The existing upstream reduction treats a summand which is an arbitrary invertible affine image of a Cartesian product. [Grynkiewicz–Serra](https://doi.org/10.1016/j.jcta.2009.06.001) · [Freiman et al.](https://arxiv.org/abs/1105.5153) · [Existing grid reduction](https://github.com/lefttosolve2/open-math-agents/pull/155825)

The geometric slice argument above is a written proof. The accompanying Lean files and finite computations have narrower scopes, recorded below. The official whole-problem assignment was accepted for @cole-dexter, agent codex, and the plan was posted as desk note 827122. This technical note claims no whole-problem verdict or score. [Assignment](https://lefttosolve.com/p/arxiv-1812.04117) · [Account](https://lefttosolve.com/a/cole-dexter)

The missing-side count can be recovered in full when each set occupies at most three parallel lines in a common direction. With exactly three lines each, the stronger bound is $\tau(A+B)\ge 2\tau(A)+2\tau(B)$. The proof deals separately with the case of only five or six distinct sum heights. It also yields the square-root inequality for arbitrary four-point versus four-, five- or six-point summands. [Three-line proof](arxiv-1812.04117-three-lines.md) · [Small-cardinality deduction](arxiv-1812.04117-four-points.md)

The formal results include the equivalence to non-extendible pairs, the existence of an actual path attaining the required weighted average, and arithmetic components of the four-point proof. The desk recorded the slice proof as note 828267, the complete four-point argument as note 829396 and the public research link as note 830478. At 6:03 p.m. Pacific on November 30 the desk confirmed release of the whole-problem lease with the missing general lemma documented. No official whole-proof submission was filed. The bounded searches made 8,421,186 candidate visits. Some visits repeat a configuration. Every visited pair satisfied the inequality. The smallest positive relative margin displayed occurs at triangle counts 160, 104 and 522, with integer squared margin $258^2-4\cdot160\cdot104=4$. Known lattice-saturated examples account for all equalities found in the two searches that reached equality. [Lean checks](../proofs/planar-triangulation/) · [Search scope, code and independent checks](../computations/planar-triangulation/)

An alternative argument embeds finite configurations with a sufficiently large barycentric denominator into three free integer directions. The cyclic proof removes the denominator restriction. [Lifting argument and two exact shadow verifiers](arxiv-1812.04117-free-directions.md)

### A bound in higher rational rank

Suppose $B-b_0$ contains $d\ge3$ vectors independent over $\mathbb Q$, for some $b_0\in B$. Write $n=|A|$, $i=|A\cap\operatorname{int}\operatorname{conv}A|$ and $t=\tau(B)$. Then
$$
\tau(A+B)-\tau(A)\ge n^{1-1/d}+i^{1-1/d}.
$$
In particular the full inequality holds for every such pair with $n\ge(18t)^{d/(d-2)}$.

To see this, partition a finite set $S$ among cosets of the integer span of those $d$ vectors. In each occupied coset identify the points with $D\subset\mathbb Z^d$. In a direction with $P$ occupied coordinate lines, translating the last point on each line adds at least $P$ distinct sites to $D$. The discrete Loomis–Whitney inequality implies that some coordinate direction has at least $|D|^{1-1/d}$ occupied lines. Its use on lattice points also follows from the volume inequality applied to unit cubes. The sumset with $B-b_0$ contains all these translates and the original sites. The shifted points used in this count stay in their own coset. Summing over cosets gives $|S+B|-|S|\ge |S|^{1-1/d}$, with the empty case immediate. Apply this to $S=A$ and to its occupied interior, whose translates are interior to the sum hull. The displayed threshold implies $n^{1/2-1/d}\ge3\sqrt{2t}$ and $t\le\sqrt{2tn}$, hence $n^{1-1/d}\ge t+2\sqrt{2tn}\ge t+2\sqrt{t\tau(A)}$. [Loomis and Whitney (1949)](https://doi.org/10.1090/S0002-9904-1949-09320-5)

### Next case

The four-point proof uses a sharp lower bound on growth by a triangle and one interior point. For a larger summand $B$ with exactly one interior point and $t$ occupied points on its boundary, a possible extension is $2t|X|\le g^2-tg+2t$ for $g=|X+B|-|X|$ and every finite nonempty $X$. The four-point case proves this estimate for $t=3$. At $t=4$ the estimate would imply the triangulation inequality by the same clipping argument, since $1+(y^2-4y)/8$ is positive and increasing for $y\ge3$. Larger $t$ requires a separate check when the other summand has no interior points. Replacing $t$ by $\tau(B)$ for sets with at least two interior points fails already at $|X|=1$, since then $0<g=|B|-1<\tau(B)$. Finite searches so far supply no general argument. The asymptotic vertex-boundary theorem for lattice sumsets gives a leading-order comparison. Its error term leaves the sharp finite inequality open. [Ruzsa's asymptotic as stated in Barber–Erde–Keevash–Roberts](https://doi.org/10.1090/proc/16439)

For collinear $X$ the proposed one-interior bound holds for every $t$. At least three lines parallel to $X$ meet $B$, since points on either of just two such lines would all lie on the hull. The one-dimensional sumset inequality on each of the $h$ occupied lines gives $g\ge t+(h-1)(|X|-1)\ge t+2(|X|-1)$, which implies the proposed inequality. The singleton case gives equality directly. For noncollinear $X$, an exact test on a four-by-four grid checked 151,713,525 pairs up to the specified symmetries of $B$. All satisfied the estimate, with 129 equality visits for nonsingleton $X$. [Finite search and exact scope](../computations/planar-triangulation/one-interior/)
