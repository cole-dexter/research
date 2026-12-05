# Integral slices and equality in the directional triangulation bound

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let $Q$ be a full-dimensional lattice polygon in a rank-two lattice $\Lambda$. Suppose there exists a primitive lattice vector $v$ such that every primitive edge direction $e$ of $Q$ satisfies $|\det_\Lambda(v,e)|\le1$. Put $B=Q\cap\Lambda$. For every finite noncollinear real planar set $A$, the original triangulation inequality holds. Moreover,

$$
\sqrt{\tau(A+B)}=\sqrt{\tau(A)}+\sqrt{\tau(B)}
$$

if and only if a translate of $A$ is the full lattice set of a lattice polygon positively homothetic to $Q$.

The **sign** is an immediate instance of the [previous arbitrary-height row theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition). In unimodular coordinates take $v=(1,0)$ and put the bottom of $Q$ at height zero. Every nonhorizontal primitive edge has vertical step $1$ or $-1$. At every integer height $j$ between zero and the top $s$, the hull section therefore has integer endpoints and $B_j$ is its full integer interval. The earlier theorem asks only that the endpoints of each intermediate occupied row of $B$ belong to $B$. It imposes no height-spacing or lattice condition on $A$. It gives the stronger inequality

$$
 \tau(A+B)\ \ge\ (1+s/r)\tau(A)+(1+r/s)\tau(B),                 \tag{1}
$$

where $r+1$ is the number of distinct occupied heights of $A$. The square-root bound follows by AM–GM. In particular this sign already covers every filled polygon with three pairwise unimodular edge directions, with or without central symmetry. It also permits arbitrarily many distinct nonhorizontal slopes, all integers in these coordinates. For example, on rows $j=0,\ldots,d$ take all sites between $j(j-1)/2$ and $d^2$. The left boundary has successive slopes $0,1,\ldots,d-1$ in the horizontal coordinate per unit of height, while the right boundary is vertical. The [three-direction hexagon theorem](three-direction-hexagon.md) additionally gives a simultaneous bound using the three projection counts. The equality proof below gives both directional and square-root rigidity throughout the larger class.

For convex bodies, Freiman, Grynkiewicz, Serra and Stanchescu characterized equality in the projection form of Bonnesen’s area inequality by parallel stretches of homothetic bodies. This is precisely the continuous endpoint geometry in (5). Their Theorem 2.1 gives discrete trapezoid extremizers for the ordinary cardinality inequality with line counts. The argument below recovers lattice saturation and the continuous profiles from equality in the triangle count and bounds the surplus by discrepancies between actual finite rows. [Freiman–Grynkiewicz–Serra–Stanchescu, Theorems 2.1 and 4.2](https://arxiv.org/abs/1105.5153)

## What the path argument retains

For $X=A,B$ write $X_i$ for the finite set of horizontal coordinates in its $i$th occupied row, indexed from zero. Set $C=A+B$. In an intermediate row the contribution to $\tau$ is $2(|X_i|-1)+d_i$, with $d_i$ the number of missing hull endpoints; at either extreme row it is $|X_i|-1$. This follows from $\tau(X)=|X|+|X\cap\operatorname{int}\operatorname{conv}(X)|-2$. Every intermediate row contributes at least one. Indeed a singleton cannot occupy both ends of the nondegenerate hull section.

Each monotone path from $(0,0)$ to $(r,s)$ selects $r+s+1$ distinct sum heights in order, including the extreme heights. For a visited pair $(i,j)$ put $F=A_i+B_j$ and let $C_*$ be the actual row at the selected height. The local lower bound used in the row theorem retains the contribution from $|A_i|+|B_j|-1$ sites and from the marks of $A_i$ (zero by convention at extreme input rows). At an intermediate output height, the surplus over this estimate is at least

$$
        |C_*\setminus F|+2\bigl(|F|-(|A_i|+|B_j|-1)\bigr).       \tag{2}
$$

Indeed every mark of $A_i$ remains a missing side for $F$ relative to the actual output hull. Adding a site to $F$ costs two units and can remove at most one mark. The extreme output rows give the ordinary one-dimensional cardinality surplus; there the split is unique. The row theorem averages the local estimates over a finite collection of paths, with average exactly the right-hand side of (1).

It follows that (1)'s surplus is at least the number of actual heights of $C$ beyond $r+s+1$. In particular, equality forces the occupied heights of $A$ to be a translate of $\{0,\ldots,r\}$. To see this, their sum with $\{0,\ldots,s\}$ has minimum possible size $r+s+1$ only in that case: split the set into cosets modulo $\mathbb Z$, each of which grows by at least $s$; a gap in a single coset costs an extra site at the first unit addition. From now on translate the bottom height of $A$ to zero when its levels are consecutive.

Here is a quantitative remainder in these coordinates. For $1\le i\le r$ and $1\le j\le s$, let $\ell_{ij}$ be the number of integers in the overlap of the half-open intervals $[(i-1)s,is)$ and $[(j-1)r,jr)$. Then the surplus over (1) is at least

$$
 \frac1{2rs}\sum_{i,j}\ell_{ij}
       \left|(A_i+B_{j-1})\mathbin\triangle(A_{i-1}+B_j)\right|.   \tag{3}
$$

For the path average, schedule the $i$th horizontal index step at $(i-1)s+a$ and the $j$th vertical index step at $(j-1)r+b$, where $a=0,\ldots,s-1$ and $b=0,\ldots,r-1$ are independent and uniform. A fair common bit orders all ties. For each of the $\ell_{ij}$ shared clock times exactly one pair of offsets ties these steps. Its two possible middle visits are $(i,j-1)$ and $(i-1,j)$, both at physical sum height $i+j-1$ strictly between zero and $r+s$. The two candidate sets lie in that same $C_{i+j-1}$. The sum of their missing-site counts is at least their symmetric difference. At a fixed choice of offsets each tied event has a distinct middle visit, so (2) pays once per event even when several times are tied. Averaging proves (3).

## Rigidity and converse

Suppose equality holds in (1). Each path of the finite average attains all its local lower bounds. Thus $C_{i+j}=A_i+B_j$ with $|A_i+B_j|=|A_i|+|B_j|-1$ for every visited pair. At the extreme heights the same conclusion follows from unique splitting and equality of the one-dimensional bound. By (3), for each pair with $\ell_{ij}>0$,

$$
                  A_i+B_{j-1}=A_{i-1}+B_j.                         \tag{4}
$$

The differences between successive row minima of $A$ therefore equal those between the corresponding row minima of $B$, and similarly for maxima and cardinalities. For cardinalities use the minimal sizes at the two visited pairs. Each $i$ has such a $j$. Thus $\max A_i-\min A_i-(|A_i|-1)$ is independent of $i$, since it vanishes on every full lattice interval $B_j$.

At least one row of $B$ contains two or more sites: otherwise, since intermediate hull slices have distinct integer endpoints, $s=1$ and $B$ would have just two sites. Every path visits that row. The minimal sum cardinality there implies that the corresponding $A_i$ is a translate of a full unit lattice interval, by the same one-dimensional argument as for the heights. Hence the common difference between width and cardinality minus one is zero. Equation (4) propagates the lattice coset of this row in both directions: if one $A$ row belongs to $x_0+\mathbb Z$, all its sums with any $B$ row do also and the adjacent $A$ row is in the same coset. All rows of $A$ are consequently full unit intervals in that coset.

Translate horizontally to the common lattice. Denote the piecewise-linear left and right endpoints of the horizontal sections of $Q$ by $L_Q,U_Q$. The endpoint interpolants for the rows of $A$ have slopes equal to those of $Q$ at proportionally corresponding heights. Indeed, the normalized step intervals $((i-1)/r,i/r)$ and $((j-1)/s,j/s)$ have positive overlap precisely when $\ell_{ij}>0$, so the difference identities from (4) identify their slopes everywhere except breakpoints. Writing $\lambda=r/s$, the two interpolants are

$$
 L_P(y)=\lambda L_Q(y/\lambda)+c_-,\qquad
 U_P(y)=\lambda U_Q(y/\lambda)+c_+,\quad 0\le y\le r.            \tag{5}
$$

They are convex and concave, respectively, and linear between consecutive occupied heights. They give the actual endpoints of $P=\operatorname{conv} A$ because their row extrema belong to $A$. Thus $A$ fills its lattice hull.

Conversely, suppose a translate of $A$ fills a lattice polygon with profiles (5) in these coordinates. Every integer row of $P$ has integral endpoints, since its boundary slopes are integral and its vertices are lattice points. Both hulls and their sum have full lattice support in the following identity:

$$
                      A+B=(P+Q)\cap\mathbb Z^2 .                   \tag{6}
$$

Take consecutive heights $a,b$ of the ordered union of the break heights of $L_Q,U_Q$, including $0,s$. The corresponding break heights $\lambda a,\lambda b$ in $P$ are integers because each interior break gives a vertex on at least one side. For any integer sum height between $(1+\lambda)a$ and $(1+\lambda)b$, choose an integer split $i+j$ with $i\in[\lambda a,\lambda b]$ and $j\in[a,b]$. Both endpoints can be attained at this same split. Convexity gives the lower sum profile $(1+\lambda)L_Q((i+j)/(1+\lambda))+c_-$, and concavity gives its upper analogue. On the shared interval both functions are affine, attaining these bounds at the chosen split. Since both input rows are full intervals, all output lattice ordinates occur.

Put $t=2\operatorname{area} Q$. Integrating the widths gives $\tau(A)=\lambda^2t+2r(c_+-c_-)$, and (6) gives $\tau(C)=(1+\lambda)^2t+2(r+s)(c_+-c_-)$. These formulas attain (1). This proves the stated directional equality characterization. For square-root equality the AM–GM step additionally forces $\tau(A)=\lambda^2t$, hence $c_+=c_-$. Conversely a full positively homothetic lattice hull has this form with equal constants. Translations of either input do not affect the conclusion.

[Original problem and previously known saturated homothetic equality examples](https://doi.org/10.1007/s00454-019-00131-9) · [Exact finite checks of the directional remainder and both equality characterizations](../../checks/planar-triangulation/integral_slice_equality.py)
