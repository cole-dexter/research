# Two triangular exceptions to an eight-slot projection and a proof for the cyclic one

Cole Dexter and GPT 6.2 Astra. All geometry here concerns six distinct real planar sites with exactly three strictly interior sites. The other three are the vertices of their nondegenerate hull triangle. A chord direction is *simple* if it equates just one pair of heights. Five distinct real heights are *narrow* if they fit in an eight-term real arithmetic progression.

## Classification

If every simple direction is narrow, the six sites are affinely equivalent to precisely one of these two classes. Each row lists the three triples of barycentric numerators with respect to the ordered hull vertices; all denominators are seven.

| Class | Interior numerators | Grid representatives |
|---|---|---:|
| Three collinear interior sites | $(1,1,5),(2,2,3),(3,3,1)$ | 144 |
| Cyclic | $(1,2,4),(2,4,1),(4,1,2)$ | 40 |

Both classes occur, and each has at least two simple directions. The real-to-finite reduction is the one in the [six-slot proof](six-site-two-interiors.md), with the following changes and exact results.

1. **No simple direction.** Rotate a generic linear functional through a half-turn. Every critical event reverses contiguous tied blocks in the current order. At least two unordered pairs reverse at each event; they can cross only once, so each block is increasing in its initial labels before the reversal. The code permits every block size up to five, which covers all noncollinear six-point configurations. Every label on the first or last block at an event is on a supporting line. There are 28 completed abstract paths marking five boundary labels and 28 marking six. None permits just three boundary sites.
2. **Exactly one simple direction.** Normalize the occupied heights to a five-subset of $\{0,\ldots,7\}$ containing 0. Choose which height occurs twice. The 35 sets and five choices give 175 cases. Scale the two abscissae at the double height to 0 and 1, and shear to give the site at the least singleton height abscissa zero. The 14 remaining chord slopes $\Delta x/\Delta y$ are affine functions of three real parameters. Multiplication by 420 clears all denominators. At a still-unique form, branch on its equality to all other forms compatible with the current equations, reducing the dimension each time. Exact elimination leaves 11 isolated solutions and no positive-dimensional cases. Eight have one interior site, and the other three have two. None is triangular with three interior sites.
3. **At least two simple directions.** Two narrow nonparallel directions give independent affine coordinates, each with five distinct values in $\{0,\ldots,7\}$ including 0 and exactly one repeated value. Form each of the 175 multisets on each axis, sort the first, and apply every distinct permutation to the second. Within the doubled abscissa insist on strictly increasing ordinates. This rejects repeated sites and counts a coordinate set once. Compute the exact convex hull and retain just the strictly triangular configurations with three occupied interiors; keep configurations with four on a line. Determine whether any chord has five distinct determinant heights of normalized diameter at least eight, after subtracting the least height and dividing by the gcd. For integer heights, this detects precisely failure to fit in an eight-term real arithmetic progression.

There are 141,480 retained grid sets, including 4,648 with four collinear. Of these, 184 have all simple directions narrow, including 144 four-collinear sets. For each survivor calculate the three barycentric triples of its interior points. Express all nine rational entries over their least common positive denominator, sort the triples, and choose the lexicographically smallest tuple under all six permutations of the *common* vertex ordering. This is a full affine invariant since matching the hull vertices determines the affine map and the triples then determine its action on all three interior sites. The two resulting keys and multiplicities are shown above. The grid counts do not quotient by affine equivalence; the keys do. The integer file [grid checker](../../checks/planar-triangulation/six_triangle/grid.cpp) also records one coordinate representative per class.

## Simultaneous compression resolves the cyclic class

Let $B$ be the cyclic triangle. After an affine change write its vertices as $(0,0),(7,0),(0,7)$ and the three interior sites as $(1,2),(2,4),(4,1)$. Let $A$ be any finite noncollinear real planar set, $I_A$ its set of occupied strict interiors, $C=A+B$, and $I_C$ the corresponding interior set. Put $n=|A|$, $i=|I_A|$, $G=|C|-n+|I_C|-i$. The goal is $(G-7)^2\ge28(n+i-2)$ with $G\ge7$.

Replace each horizontal fiber of each of $A,I_A,B,I_B,C,I_C$ by an initial integer interval of its actual size, retaining its real height. Denote this operation by a star. If $X+Y\subseteq Z$, then $X^*+Y^*\subseteq Z^*$: for each pair of nonempty fibers of sizes $p,q$, their real sum has at least $p+q-1$ points; the corresponding sum of initial intervals is the initial interval of exactly this length. Consequently
$$
 C^*\supseteq A^*+B^*,\qquad I_C^*\supseteq I_A^*+B^*,\qquad I_C^*\supseteq A^*+I_B^*.
$$
The original inclusions use strict interior points plus any point in the other hull. On level zero $B^*$ has heights $T=\{0,1,2,4,7\}$ and $I_B^*$ has $R=\{1,2,4\}$. The only point of level one of $B^*$ is at height zero.

For real heights $U$ of size $s$, adding $T$ costs at least $k(1)=4$, $k(2)=k(3)=6$, and $k(s)=7$ for $s\ge4$. To see this, the translates $u+T$ in different cosets of $\mathbb Z$ are disjoint, and every nonempty coset costs at least four by the ordered one-dimensional inequality. In a single coset, a consecutive gap larger than seven in $U$ separates disjoint sums and again gives cost at least eight. For sizes two through four we may therefore take the minimum at integer gaps from 1 to 7, with the minimum translated to zero. Exhaustive exact enumeration gives the costs displayed (at size four this is $7^3=343$ cases). Larger sets retain the four-site bound by appending the remaining sites in increasing order. Adding $R$ costs $\ell(1)=2$, $\ell(s)=3$ for $s\ge2$ as lower bounds: the three positive differences in $R$ are distinct, so two different translates meet in at most one site; append further source sites at the maximum.

For a level $l\ge0$, let $x,y$ be the numbers of its heights in $A^*,I_A^*$, so $0\le y\le x$. The output cardinalities on that level in $C^*,I_C^*$ need not be equal to the lower bounds given by the inclusions. Subtract $x+y$ from their sum to define the actual joint charge $d_l$. For $x>0$ and with $k(0)=0$,
$$
 d_l\ge k(x)+\max\{k(y),\,x+\ell(x)-y\}.
$$
For $x=0$ the charge is nonnegative as well. Since the second level of $B^*$ contains height zero, those output levels at $l+1$ also have at least $x$ and $y$ sites, respectively. Subtracting the input sizes at $l+1$ and telescoping proves $\sum_{m>l}d_m\ge x+y$. The sum of actual charges is $G$, by preservation of every individual set cardinality.

Minimize the right side above over the splits $x+y=u$, $x\ge y\ge0$. At $u=1,\ldots,9$, the minimum costs are
$$
  7,8,10,11,12,12,13,13,13 .
$$
For $u\ge10$, $x\ge5$ gives the first cost seven. If $y\ge4$ its cost is also seven; if $y\le3$, then $x+3-y\ge13-2y\ge7$. A balanced split attains 14. Denote these minima by $K(u)$.

Let $f(g)$ be the optimum abstract sum of source sizes with total budget at most $g$, positive layer sizes $u$, costs at least $K(u)$, and remaining tail budget at least $u$ after each layer. The empty list is allowed and surplus may be assigned to terminal reserve. For $g\ge1$ the exact recurrence takes the maximum of $f(g-1)$ and $u+f(g-K(u))$ over $u>0$ with $u+K(u)\le g$, from $f(0)=0$. The checker evaluates all $g\le39$ and verifies $28f(g)\le56+(g-7)^2$ by integers. For $g\ge40$ put $P(g)=2+(g-7)^2/28$. A layer of cost 14 has $P(g)-P(g-14)=g-14\ge u$. All other positive costs are 7 to 13 with $u\le9$. At $g\ge40$ their gains $K(2g-14-K)/28$ are at least $7(80-14-7)/28>9$, since this quadratic is increasing in $K$ on that interval. Also $P(g)\ge P(g-1)$ there. Induction proves $n+i\le f(G)\le P(G)$. Finally $|C|-n\ge5$, while the interior triple and $A$ give $|I_C|-i\ge n+2-i\ge5$. Thus $G\ge7$ and the scalar inequality proves the desired triangulation inequality.

## Replay

Run the following commands in `checks/planar-triangulation/six_triangle/` within the repository root.

~~~sh
python3 -B one.py
c++ -std=c++17 -O2 -Wall -Wextra -Werror grid.cpp -o /tmp/triangle-seven-grid && /tmp/triangle-seven-grid
python3 -B joint.py
~~~

All search bounds and tests use exact arithmetic. The cyclic-class certificate and its abstract charge recurrence are in [joint.py](../../checks/planar-triangulation/six_triangle/joint.py). The finite checks establish the displayed bases; the inequality covers every real input and every budget by the analytic reductions and induction.
