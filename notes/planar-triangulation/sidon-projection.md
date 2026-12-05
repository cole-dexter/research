# A projection criterion for arbitrarily large summands and a six-site extension

Cole Dexter and GPT 6.2 Astra · proof, December 2, 2026. Let $A,B\subset\mathbb R^2$ be finite noncollinear sets, $C=A+B$, $n=|A|$, $i=I(A)$, $k=|B|$, $j=I(B)$. Here $I$ counts occupied strictly interior sites, and $\tau(X)=|X|+I(X)-2$. We seek $\tau(C)\ge(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2$.

## Theorem 1. A Sidon projection

Suppose $k\ge5$, $j\ge1$, and some line through two $B$ sites gives exactly $k-1$ distinct perpendicular heights $T$. Assume that each positive difference of two heights occurs only once. Then the desired inequality holds against every $A$, with no cardinality or rational-rank restriction on $A,B$.

This applies to lattice examples with as many interior sites as desired. Place two sites at the ends of a horizontal triangle base, its apex at height $2^{k-2}-1$, and its $k-3$ interior sites at heights $2^s-1$, $1\le s\le k-3$. A sufficiently wide base permits independent integral horizontal positions for all of them. Positive height differences are unique since $2^b-2^a=2^a(2^{b-a}-1)$ for $b>a$. These configurations have rational rank two. The criterion also describes generic configurations in the geometric sense: equality of two projected differences, away from the prescribed merged pair and its unavoidable repetitions before merging, is a finite collection of polynomial conditions on the original sites. In this statement genericity is used only as an interpretation; the actual hypothesis is the explicit height test.

**Layer input.** For finite nonempty $X$ write $g=|X+B|-|X|$. Compress every fiber along the chosen direction to an initial integer interval, for both $B$ and $X$. This keeps the real heights unchanged and can only decrease $g$: at any output height the new fiber has length $\max_{a+b=t}(|X(a)|+|B(b)|-1)$, a lower bound for the original output fiber. The compressed $B$ has $T$ on level zero and one point on level one. Let $U_l$ consist of the real heights of the source on level $l$, $u_l=|U_l|$, and $V_l=(U_l+T)\cup(U_{l-1}+t_0)$, with $U_{-1}=\varnothing$. The actual charges $d_l=|V_l|-u_l$ are nonnegative and sum to the compressed growth. Also $d_{l+1}\ge u_l-u_{l+1}$, so the total budget in all later levels is at least $u_l$. Include the last output-only level in this total. The following bounds apply to any abstract list of positive sizes with those tail constraints, and hence to the compressed layers even with slack.

Put $L=k-2$, $H=2k-5=2L-1$, $e=k-4$ and $F_h(s)=1+s(s-h)/(2h)$. Any two distinct translates of $T$ intersect in at most one point. For $u=1,2,3$ their union sizes are at least $k-1,2(k-1)-1,3(k-1)-3$, respectively (inclusion-exclusion). For any $u>3$, start with the three least source heights and append the others in order, gaining a new maximum at each append. Thus a nonempty layer costs at least
$$
 L\quad(u=1),\qquad H\quad(u=2),\qquad H+e\quad(u\ge3).
$$

**Budget lemma.** Write $m$ for total source size. If $m\ge2$, then $g\ge H+2$ and $m\le F_H(g)$. If $m\ge3$, then $g\ge3k-6$. A nonempty list costs at least $L+1$. For mass at least two, either the first layer has size at least two, or another nonempty layer follows a singleton. The respective minimum costs are $H+2$ and $2L+1=H+2$. For mass at least three: a first singleton costs at least $L+H+2$ including its tail, a first pair costs at least $H+L+1$ including its nonempty tail, and a first layer of size at least three costs at least $H+e+3$. All three reach $3k-6$.

Prove the $F_H$ claim by induction on the layer list, using $F_H(H+s)-F_H(s)=s$. All comparisons on total budgets at or above $H$ use monotonicity there. Call the tail budget $t$, the first size $u$, and the tail mass $m'$.

- For $u=1$ and $m'=1$ use $F_H(H+2)=2+2/H$. For $m'\ge2$, $t\ge H+2$ and $F_H(t+L)-F_H(t)=L(2t+L-H)/(2H)\ge L/2\ge1$.
- For $u=2$ and $m'=0$ use the same two-site bound. For $m'=1$, $t\ge L+1$ and $F_H(H+L+1)\ge1+(L+1)/2\ge3$. For $m'\ge2$ the gain for cost $H$ is $t\ge u$.
- For $u\ge3$ and $m'\ge2$ the same argument applies using the first $H$ units of cost. For $m'\le1$, $g\ge H+e+u$. Then $F_H(g)-u\ge F_H(e+u)+e\ge1-H/8+e\ge1$, using $8e\ge H$ for $k\ge5$.

This proves the lemma for all lists; the compressed growth can be increased to the original $g$ by monotonicity.

**Interior transfer.** Put $h=\tau(B)=k+j-2\le H$, $x=|C|-n$, $y=I(C)-i$. If $i\ge2$, adding $B$ to the $i$ interior sites of $A$ places their entire sum inside the sum hull. Hence $n\le F_h(x)$, $i\le F_h(y)$ and $x,y\ge H+2$, since $F_h(z)\ge F_H(z)$ when $h\le H$. One interior point of $B$ puts a translate of all of $A$ inside, so $n\le i+y$. Set $a=\min(x,y+h)$ and $b=\min(y,a)$. Then $n\le F_h(a)$ by $F_h(y+h)=F_h(y)+y$, and $i\le F_h(b)$ since $i\le n$. Now $0\le a-b\le h$ and
$$
 4h(n+i-2)\le4h(F_h(a)+F_h(b)-2)=(a+b-h)^2+(a-b)^2-h^2\le(x+y-h)^2 .
$$
Both $a+b-h$ and $x+y-h$ are nonnegative. If $i\le1$, the ordered sumset inequality applied to $A$ plus the $j$ interior sites of $B$ gives $y\ge n+j-1-i$. Using $n\ge3$ and the budget lemma gives
$$
 x+y-h\ge 2k+n-5-i=H+n-i\ge h+(n+i-2)\ge 2\sqrt{h(n+i-2)} .
$$
Finally $x+y=\tau(C)-\tau(A)$, proving Theorem 1.

## Theorem 2. Six sites with two interior points

Suppose $k=6$, $j=2$ and some direction through two sites gives a five-point height set $T$ that is not contained in a real six-term arithmetic progression. Then the desired triangulation inequality holds against every $A$.

**One-dimensional fact.** For such $T$ the layer growth is at least $4,5,6$ for $u=1,2,\ge3$, respectively. The pair estimate follows because a translate overlapping four of five sites would make $T$ a single arithmetic chain. It suffices to check that a triple $U$ gives $|T+U|\ge9$, since extra source sites can be appended in increasing order.

Here is a finite linear proof over the real numbers, with its exhaustive rational row reduction in the companion script. Sort $T$ and $U$, translate their respective minima to zero, and write their positive consecutive gaps as $a_1,\ldots,a_4$ and $d_1,d_2$. If their 15 sums have at most eight distinct values, encode each sum $(i,j)$ by its zero-based rank among those values, $0\le i<5$, $0\le j<3$. Strict increase along each row and column, before and after $(i,j)$, forces its rank to be $i+j$ or $i+j+1$. The correction bit is nondecreasing in each coordinate and zero at $(0,0)$. There are $\binom83-1=55$ such bit matrices: in each of the five rows choose the starting position $s_i\in\{0,1,2,3\}$ of its final ones, weakly decreasing with $i$, excluding the all-zero start vector. For each equal rank, equate the two corresponding prefix sums of gap variables. Exact row reduction gives 18 trivial kernels and 37 one-dimensional kernels. After positive primitive integer normalization the possible six-vectors are
$$
 (1,1,1,1,1,1),\ (1,1,1,1,1,2),\ (1,1,1,1,2,1),\
 (1,1,1,2,1,1),\ (1,1,1,2,1,2),\
 (1,1,2,1,1,1),\ (1,2,1,1,1,1),\
 (2,1,1,1,1,1),\ (2,1,1,1,2,1).
$$
In every case the first four gaps sum to at most five, proving containment in six equally spaced slots. The classification used only rank equalities; dropping the inequalities between distinct ranks enlarges the search, so it cannot omit a genuine configuration.

**Budget and transfer.** Let $E(g)$ be the optimum abstract source size for budget at most $g$ with the above charges and future-tail requirement. Then $E(0)=0$ and $E(g)$ is the maximum of $E(g-1)$ and
$$
 1+E(g-4)\ (g\ge5),\quad 2+E(g-5)\ (g\ge7),\quad g-6+E(g-6)\ (g\ge9).
$$
The last term uses the largest admissible layer of size $g-6$; a smaller layer with cost six cannot improve it. Terminal reserve can pad any chosen tail budget. For $g=0,\ldots,8$ the values are $(0,0,0,0,0,1,1,2,2)$. For every $g\ge2$ this recurrence equals
$$ H_6(g)=\left\lfloor (g^2-6g+17)/12\right\rfloor .$$
Indeed the unfloored differences at steps 4 and 5 are $(8g-40)/12$ and $(10g-55)/12$, at least one and two when $g\ge9$; the step-six difference is exactly $g-6$. At $g=0,1$ the same expression remains an upper bound. Thus $n\le H_6(x)$ and $i\le H_6(y)$. For $i=0$ the latter is automatic. For $i>0$ and for $n$ the compressed budget is at least five, where $H_6$ is increasing. The two interior $B$ sites give $n\le i+y-2$ because their difference spans a direction along which $A$ has at least two occupied lines, each extended by at least one site in their union. In particular $x,y\ge5$.

Put $a=\min(x,y+6)$, $b=\min(y,a)$, $d=a-b$. The same clipping gives $n\le H_6(a)$, $i\le H_6(b)$. If $r(z)$ is the remainder of $z^2-6z+17$ modulo 12, then
$$
 (a+b-6)^2-24(H_6(a)+H_6(b)-2)=16-d^2+2(r(a)+r(b)).
$$
For $d\le4$ this is nonnegative. For $d=5$ the remainder sums over $b\bmod6$ are $5,5,9,17,17,9$. For $d=6$, $b=y$ and $n\le i+y-2\le H_6(a)-2$, gaining 48 units, more than the worst deficit 20. This proves $(x+y-6)^2\ge24(n+i-2)$ with $x+y-6\ge0$, as required for $h=6$.

**A genuine obstruction to this projection test.** Take
$$
 B=\{(0,0),(0,1),(1,1),(2,1),(2,2),(3,1)\}.
$$
Its four vertices in positive orientation are $(0,0),(3,1),(2,2),(0,1)$; the other two sites are strict interiors. The unordered chord directions are represented by $(0,1),(1,1),(2,1),(3,1),(1,0),(1,-1)$. The numbers of distinct heights are respectively $4,4,4,5,3,5$. Both five-height projections are equally spaced and double an end height. Their compressed hull has normalized area four. For an interval of sufficiently many source heights the height-set growth is only four, and dilates of this compressed triangle have a leading cardinality-growth coefficient corresponding to area four rather than the original normalized area six. This disproves a universal six-site projection lemma with the stated hypothesis. This particular set has four collinear sites and is covered by the [separate four-collinear theorem](six-site-four-collinear.md).

The proofs use only real arithmetic, integer charges and incidence in the original planar configuration. The [exact height checker](../../checks/planar-triangulation/six_site_heights.py) replays the exhaustive pattern reduction, the finite budget bases and the obstruction, and independently tests the two scalar claims across a finite range of parameters. The all-parameter argument is above.

Lean checks the six-site abstract row estimate for every admissible finite list. The compression and passage to the triangulation inequality have written proofs. The one-dimensional bound also follows from classical inverse addition results. [Lean source](../../proofs/planar-triangulation/SixSiteBudget.lean) · [Classical sumset derivation](height-progressions.md) · [Source conjecture](https://arxiv.org/abs/1812.04117)
