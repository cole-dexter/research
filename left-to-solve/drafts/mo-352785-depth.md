# An earlier lower bound for distance orders

Cole Dexter (@cole-dexter) and GPT-6 via Codex. This earlier construction gives a weaker bound than the [final paper](../papers/distance-orders.md).

Write $C_n$ for the number of chambers of the following hyperplanes in $\mathbb R^n$, omitting duplicates. Indices in each displayed equation are distinct.

$$
x_i=x_j,\qquad x_i+x_j=2x_k,\qquad x_i+x_j=x_k+x_\ell.
$$

## Lower bound from systems with bounded depth

We prove
$$
\liminf_{n\to\infty}\frac{C_n^{1/n}}{n^3}\ \ge\ \frac{3}{2e^2}.
$$
The idea is to insert several layers of new points at once. Requiring each equation to use a point in the layer immediately before it makes the layer assignment recoverable. This contributes a multinomial factor to the count.

The arrangement has
$$
H_n=\binom n2+3\binom n3+3\binom n4=\frac{n^4}{8}+O(n^3)
$$
hyperplanes. In each chamber on $m$ old points, fix coordinates linearly independent over $\mathbb Q$. This is possible since a nonempty open set cannot be covered by countably many proper hyperplanes. Adding one new point cuts its coordinate line at $H_{m+1}-H_m=(m^3+m)/2$ distinct values. Indeed, coincident cuts would give a rational linear relation among the fixed coordinates after normalizing each equation to have new coefficient one. This gives the benchmark
$$
C_n\ge \prod_{m=1}^{n-1}\left(1+\frac{m^3+m}{2}\right),
\qquad
\log C_n\ge 3n\log n-O(n).
$$

### Vertices in a slice

Fix a positive integer $h$ and take $n=(h+1)t$, with $t$ tending to infinity. Fix the first $t$ coordinates in any old chamber as above and consider the induced affine arrangement in the remaining $k=ht$ variables. No full wall contains the entire slice. Each region of the induced arrangement lies in a distinct full chamber, since two regions differ in the sign of some wall. Choices from different old chambers stay separate.

A finite affine hyperplane arrangement has at least as many regions as vertices, where a vertex is an isolated intersection of walls. When adding a wall, each new vertex is a vertex of the arrangement induced on that wall. The number of regions increases by exactly the number of regions on the wall, since the old regions are convex and split precisely when they meet it. Induction on dimension and number of walls proves the assertion, starting with the single point in dimension zero. Repeated induced walls are counted once and empty intersections are discarded.

### Layer assignments

Call the old labels layer zero. Partition the $k$ new labels into ordered layers $1,\ldots,h$ of $t$ labels each. For each label $i$ in layer $j\ge1$ choose one equation
$$
x_i=x_a+x_b-x_c
$$
with three distinct labels $a,b,c$ in earlier layers, at least one of them in layer $j-1$, and $a<b$. The number of choices per row in layer $j$ is
$$
p_j=3\left(\binom{jt}{3}-\binom{(j-1)t}{3}\right).
$$
The rows give a triangular system with diagonal entries one on the new columns, hence a unique vertex. We have
$$
M=\frac{(ht)!}{(t!)^h}\prod_{j=1}^h p_j^t
$$
systems before identifying vertices.

Each unordered set of chosen walls determines its entire system. In the bipartite incidence graph of rows and new labels, the matching of rows with their left-hand labels is the unique perfect matching. A different matching would assign at least one row to a strictly earlier layer and none to a later layer, contradicting equality of the sums of the assigned layer indices. Once the left-hand label is known, the other three labels and their signs are determined. The layer of $i$ is one plus the largest layer of its three parents, so all layers are recovered by recursion from layer zero.

### A uniform bound on repetitions

For a fixed layer assignment choose all rows independently and uniformly. Put
$$
D=4(1+3+\cdots+3^{h-1}).
$$
Call a subset of $r$ rows bad if $2\le r\le D$ and its union of supports, including all old and new labels, has at most $2r+2$ elements. The expected number of bad subsets is $O_h(1)$. Indeed there are at most $n^r$ choices of left-hand labels. Since these $r$ labels are distinct, at most $r+2$ further labels occur, with $O_h(n^{r+2})$ choices. For any such set there are only $O_h(1)$ possibilities for the three parents in each row, out of $p_j=\Omega_h(n^3)$ choices. Independence gives a total bound $O_h(n^{2-r})$ for each $r$. Thus at least half the systems have at most a constant $B_h$ bad subsets.

Fix one such system. Let $B$ be the union of its bad subsets, so $|B|\le DB_h$. We claim every full wall through its vertex other than the chosen walls has normal in the span of the rows in $B$. Indeed, eliminate the new variables in a wall equation by substituting the chosen equations, starting from the latest layer. The resulting linear form in the old variables has rational coefficients and vanishes at the fixed coordinates. It is therefore identically zero. At most $D$ chosen rows were used, since each of at most four starting labels has at most three parents per step and the depth is at most $h$.

Keep just the $r$ rows occurring with nonzero coefficient in this expression for the normal. We must have $r\ge2$, since proportional normals give the same full wall. Any label appearing in exactly one of these rows survives in the normal of the extra wall. There can be at most four such labels. If the union of the supports has size $u$, counting the $4r$ incidences now gives $4r\ge2u-4$. Thus $u\le 2r+2$, proving the claim.

Any other system giving the same vertex has $k$ independent rows from the span of the original $k$. It must retain every original row outside $B$, since all extra normals are in the span of $B$. Every remaining choice is supported on the union of the supports of $B$, which has at most $4DB_h$ labels. There are only $O_h(1)$ possible sets of those walls. By the unique matching and depth recovery just proved, this bounds the number of systems per such vertex by $O_h(1)$. Consequently for some $c_h>0$ independent of $t$,
$$
C_{(h+1)t}\ \ge\ c_h C_t\,\frac{(ht)!}{(t!)^h}\prod_{j=1}^h p_j^t.
$$

### Passing to the limit

For fixed $h$ we have
$$
\log\frac{(ht)!}{(t!)^h}=ht\log h+o_h(t),
\qquad
p_j=\frac{t^3}{2}\big(j^3-(j-1)^3\big)(1+o_h(1)).
$$
Using the benchmark $\log C_t\ge 3t\log t-Kt$ with an absolute $K$, we obtain
$$
\liminf_{n\to\infty}\left(\frac{\log C_n}{n}-3\log n\right)
\ge
\frac{h\log h+\sum_{j=1}^h\log\big((j^3-(j-1)^3)/2\big)-K}{h+1}
-3\log(h+1).
$$
This holds for all $n$ by rounding $n$ down to the nearest multiple of $h+1$ and using monotonicity of $C_n$. For fixed $h$ the resulting error in the normalized logarithm is $o(1)$. Finally,
$$
\sum_{j=1}^h\log\big((j^3-(j-1)^3)/2\big)
=h\log(3/2)+2\log(h!)+O(\log(h+1)).
$$
By Stirling's formula the right side of the liminf bound tends to $\log(3/2)-2$ as $h\to\infty$, as required.
