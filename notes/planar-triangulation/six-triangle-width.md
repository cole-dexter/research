# Triangular six-site summands outside the two area-seven classes

Technical note · Cole Dexter and GPT 6.2 Astra · December 2, 2026

Let the six sites of $B$ be the vertices of a triangle and three strictly interior points. For every noncollinear finite planar $A$ put $n=|A|$, $i=I(A)$, $x=|A+B|-n$, $y=I(A+B)-i$, where $I$ counts occupied interior sites. We seek $(x+y-7)^2\ge28(n+i-2)$ with $x+y\ge7$, the Matolcsi–Ruzsa triangulation inequality for $\tau(B)=7$.

## A five-height projection of primitive diameter at least eight

Assume a nonzero linear height gives exactly five values $T$ on $B$, which on translating and scaling become integers of minimum zero, gcd one, and maximum $L\ge8$. Each additional horizontal level below refers to compression *along a fiber*, leaving its height fixed. This is an intrinsic rank-two criterion: any projection along a chord of a lattice set has commensurable heights. The test sets $A$ can have arbitrary real coordinates.

For nonempty $U\subset\mathbb R$ of size $u$, the gain $|U+T|-u$ is at least the following $q(u)$:
\[
\begin{array}{c|rrrrrr}u&1&2&3&4&5&\ge6\\ \hline
q(u)&4&5&6&7&7&8.\end{array}
\tag{1}
\]
It suffices to handle $u\le6$, since appending elements after the least six supplies a new maximum each time. If $U$ meets two or more cosets modulo $\mathbb Z$, each nonempty coset gains at least four, so assume $U$ is integral with minimum zero. The singleton case is immediate. For $u\ge2$, if $U$ has gcd greater than one, $T$ meets at least two cosets modulo that gcd. Adding $U$ to each part gives at least $5+2(u-1)$ outputs, enough for (1). Otherwise both sets have gcd one.

For sets $P,Q$ of sizes $p,q\ge2$ with minima zero, $\gcd P=1$, and $\max P\ge\max Q$, Lev and Smeliansky give
\[
 |P+Q|\ge \min\{\max P+q,\ p+2q-2-\delta\},\qquad
 \delta=\mathbf1_{\max P=\max Q}.
\]
If $L>\max U$, apply this with $P=T$ to get gain at least $\min(L,u+3)$. If $\max U>L$, apply it with $P=U$ to get at least $\min(9+5-u,8)\ge8$ for $u\le6$. At equal diameters one may use either orientation; the gains are bounded below by both $\min(8,u+2)$ and $\min(13-u,7)$. These give (1) for all five remaining sizes. [Lev and Smeliansky, Acta Arithmetica 70 (1995), Theorem 2](https://doi.org/10.4064/aa-70-1-85-91)

Compress every nonempty fiber of $X$ and $B$ to the initial integer interval of its size. This preserves $|X|$ and can only decrease $|X+B|$: any original sum fiber contains at least $\max(p+q-1)$ points over constituent fiber pairs, precisely the output size after compression. Writing $U_j$ for the set of occupied heights in horizontal coordinate $j$ of the compressed input, let $u_j=|U_j|$ and $d_j$ be output count minus input count there. All five height values $T$ occur at coordinate zero, so $d_j\ge q(u_j)$ for $u_j>0$, and $d_j\ge0$ otherwise. A duplicated height occurs also at horizontal coordinate one; consequently $d_{j+1}\ge u_j-u_{j+1}$, giving $\sum_{\ell>j}d_\ell\ge u_j$. If $g=|X+B|-|X|$ and $E(g)$ is the abstract maximum input size subject to these budget and tail constraints, then the upper-bound recurrence is
\[
 E(0)=0,\quad E(g)=\max\big(\{E(g-1)\}\cup
 \{u+E(g-q(u)):u\ge1,\ g-q(u)\ge u\}\big).
\]
An upper bound is all that is needed, so no realization assertion is used.

For $g\ge13$, $E(g)\le F(g)=1+g(g-7)/14$. The exact initial values at $0,\ldots,20$ are
\[
0,0,0,0,0,1,1,2,2,3,3,4,6,6,7,9,10,12,13,15,18 .
\]
These settle the base $13\le g\le20$. For $g\ge21$, all arguments of the recurrence are at least 13. A charge $c=4,5,6,7$ gives
$F(g)-F(g-c)=c(2g-7-c)/14\ge5$, enough for every $u\le5$. For $u\ge6$ the charge is eight and
$F(g)-F(g-8)=(16g-120)/14\ge g-8\ge u$. Monotonicity handles $E(g-1)$.

The three interior points of $B$ supply $y\ge n-i+3$ for $n=3,4$ and $y\ge n-i+4$ for $n\ge5$. Indeed, call their set $H$. If $H$ is collinear, $A$ occupies at least two lines parallel to it, each gaining at least two in $A+H$. If $H$ is noncollinear, write it after an affine change as $\{0,e_1,e_2\}$. If $A$ occupies $r\ge3$ horizontal lines, $A\cup(A+e_1)$ gains at least $r$ sites and the translated top line gives at least one more. For $r=2$ the same gives at least three, or four if the top line has at least two sites. If it is a singleton with $n\ge5$, the lower line has at least four points. Translating that line vertically either hits an entirely new line, or gives at least three new points relative to the original top singleton. In the latter case one additional site on the bottom line follows from its horizontal translate. Every point of $A+H$ is strictly interior to $\operatorname{conv}(A+B)$.

For $n\ge19$, $x\ge13$ since $E(12)=6$. If $i\ge7$, $y\ge13$ by the same argument on $X=A_{\rm int}$; otherwise $y\ge n-i+4\ge17$. Thus $n\le F(x)$, $i\le F(y)$ using monotonicity beyond 13; in the empty-interior case $F(y)>0$. Put $X=\min(x,y+7)$, $Y=\min(y,X)$. We have $n\le F(X)$ by $n\le i+y$ and $F(y+7)=F(y)+y$. Also $i\le F(Y)$ since $i\le n$. As $0\le X-Y\le7$, the identity
\[
 28(F(X)+F(Y)-2)=(X+Y-7)^2+(X-Y)^2-49
\]
proves the inequality. For $3\le n\le18$ the accompanying integer checker substitutes the least possible inputs $x,y$ using the recurrence and the interior shifts for every $0\le i\le n-3$. It checks $n=19$ as an overlap. This proves the full width-eight criterion. [Scalar checker](../../checks/planar-triangulation/six_triangle/profile.py)

## Four collinear sites on a nonprogression

If four of the six sites are collinear, exactly one is a hull vertex and the other three are interior. The other two vertices lie on opposite sides of their line. Use the direction of this line for the fibers. Suppose its four sites are not an arithmetic progression. For any two distinct translates of these four points, the second introduces at least two sites: a one-site gain would make the four sites a single consecutive chain of that translation step. Appending further translates in increasing order hence gives a horizontal growth charge at least four on a fiber of size at least two, and three on a singleton.

Translate one of the four sites to zero. For the original uncompressed input $X$ denote by $h_v$ its row cardinality and $m_v$ the output row cardinality minus $h_v$. These charges are nonnegative and sum to $g$. Each of the two exterior heights gives a translate of $X$. Telescoping repeatedly towards each end in its own step size shows
\[
 h_v\le\sum_{w<v}m_w,\qquad h_v\le\sum_{w>v}m_w .
\]
At least two units of charge lie strictly outside the occupied input heights, one below and one above. Let $r$ be the number of rows of size at least two and $t$ the number of singleton rows. Hence $4r+3t\le g-2$. At each of the $r$ larger rows, put $P_v=\sum_{w<v}m_w$. Then
\[
 h_v\le\min(P_v,g-4-P_v)=(g-4)/2-|P_v+2-g/2|.
\]
The $r$ arguments $P_v+2$ are separated by at least four. Pairing extremes gives a sum of distances at least $2\lfloor r^2/2\rfloor$ to any fixed point. Therefore
\[
 |X|\le r(g-4)/2-2\lfloor r^2/2\rfloor+\lfloor(g-4r-2)/3\rfloor
       \le g^2/16-g/2+28/9.
\]
The last bound follows by using $-2\lfloor r^2/2\rfloor\le-r^2+1$ and completing the square in $r$. For $g\ge16$ the last expression is at most $F(g)$ since the difference is $g^2/112-19/9$. The integer expression gives at most $6,7,8$ for $g=13,14,15$, and at most six at every $g\le12$. This yields the same large-$n$ transfer as above. For the finite range, let $e(g)$ be the maximum of the integer expression over $0\le r\le(g-2)/4$, including zero for the empty profile. For $3\le n\le19$ use as lower bounds for $x,y$ the least $g$ with $e(g)\ge n,i$, respectively, and also $x\ge5$, $y\ge n-i+4$ as above. Use $x\ge y+3$ from the boundary inequality proved below. The companion script checks all 153 possibilities. [Finite row check](../../checks/planar-triangulation/six_triangle/four_collinear.py)

For completeness, $b(A+B)\ge b(A)+b(B)$ where $b$ counts occupied boundary sites. At each edge normal of the sum hull, the boundary sum fiber consists precisely of sums of the two exposed faces. Its count minus one is at least the sum of the two input face counts minus one on each side. Sum around the fan; a boundary polygon counts the occupied relative-interior points of each edge plus one for that edge. Normals where an input has just a vertex give zero there. This proves $x-y=b(A+B)-b(A)\ge b(B)=3$.

## The progression case

Normalize the four ray sites to $(0,0),(1,0),(2,0),(3,0)$ with the vertex at zero. A shear and nonzero rescaling of the transverse coordinate put the other two vertices at $U=(\lambda,1)$ and $V=(\lambda,-r)$ with $r>0$. The chord $UV$ meets the ray beyond all three interior sites, so $\lambda>3$. The three projections parallel to $UV,0U,0V$, respectively, all yield a height set of the form $\{0,1,2,3,w\}$ with
\[
 w=\lambda,\quad \lambda(1+r),\quad\lambda(1+1/r).
\]
Their heights are rational in the intrinsic rank-two case. In each case the height $w>3$, there are exactly five heights, and one of them is doubled. If $w=a/b$ is in reduced form, the normalized integer diameter is $a$: after multiplication by $b$, the gcd of the heights is $\gcd(a,b)=1$. Thus a failed width-eight test implies $a\le7$, hence $w\in\{7/2,4,5,6,7\}$. All three can fail only for $\lambda=7/2$ and $r=1$, because $\max(1+r,1+1/r)\ge2$. This is the unique four-collinear normalized triangle requiring another argument. For example it is affine-equivalent to the saturated lattice triangle with vertices $(0,0),(1,0),(2,7)$ and interiors $(1,1),(1,2),(1,3)$.

A separate incidence classification for configurations with no four collinear, and the separate intrinsic-rank-three theorem, are needed to reduce the entire triangle case to this model and the second determinant-seven triangle with cyclic interior barycentric coordinates $(1,2,4)/7$. The joint total/interior-fiber proof in the linked companion settles the collinear exceptional model. Its equal-area Ehrhart family defeats the separate cardinality-envelope argument at diameter seven. The cyclic model uses a second joint-fiber calculation. [Collinear determinant-seven proof](six-triangle-progression.md) [Eight-slot incidence classification](six-triangle-classification.md) · [Rank-three estimate](six-site-rational-rank.md) · [Cardinality obstruction](six-site-four-collinear.md)
