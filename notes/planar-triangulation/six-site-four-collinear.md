# Six-site envelopes, transfer and a sharp failure for triangles

Technical note, Cole Dexter and GPT 6.2 Astra, December 2, 2026.

For a fixed set $B$ with $b$ boundary sites and $k$ interior sites, let $t=b+2k-2=\tau(B)$, $c=b+k-1$ and $a=k-1$. The envelope predicted by saturated lattice dilates is
$$E(s)=\left\lfloor \frac{s^2-ts+2t+ca}{2t}\right\rfloor.$$
Indeed a saturated lattice polygon of normalized double area $t$ and boundary count $b$ has $1+(t j^2+b j)/2$ sites in its $j$th dilate and growth $tj+c$ to the next dilate. In particular the envelope is exact on those growth values. The equality $E(s+t)=E(s)+s$ holds on all integers.

For $A$ noncollinear let $n=|A|$, $i=I(A)$, $x=|A+B|-n$, $y=I(A+B)-i$. Applying the one-set cardinality estimate $|X|\le E(|X+B|-|X|)$, if available, to $A$ and its interior gives $n\le E(x)$ and $i\le E(y)$. For nonempty interior the true growth is at least $c$ and $E$ increases there; when $i=0$ the envelope is nonnegative for the two six-site parameter sets under consideration. When $k\ge1$ we also have $n\le i+y-k+1$, by ordered summation on $A+B_{\rm int}$, whose points are all interior. If $k\ge2$, the same argument on two distinct translates gives the slightly stronger $n\le i+y-2$ using the two distinct parallel occupied lines of $A$.

Clip $X=\min(x,y+t)$, $Y=\min(y,X)$. Then $i\le E(Y), n\le E(X)$, $0\le d=X-Y\le t$. Write $r_z=(z^2-tz+2t+ca)\bmod 2t$. The slack against both floor bounds is
$$ (X+Y-t)^2-4t(E(X)+E(Y)-2)=b^2-d^2+2(r_X+r_Y).$$
For $d\le b$ it is nonnegative. For $d=t$ one has $Y=y$ and $n\le E(X)-(k-1)$, so the released slack $4t(k-1)$ covers $t^2-b^2=4c(k-1)$. For $b<d<t$, nonnegativity of the displayed slack for every residue $Y\bmod t$ suffices. Conversely, a strictly negative residue yields infinitely many violations of that *scalar* implication: take $X=Y+d$, $n=E(X)$, $i=E(Y)$ and let $Y$ grow in the offending class. Since $n-i=(d/t)Y+O(1)$, every constant strengthening of $n\le i+y-O(1)$ holds eventually. This converse does not assert that the numbers are realized by physical point sets.

**Four boundary, two interiors.** Here $E_6(s)=\lfloor(s^2-6s+17)/12\rfloor$. The residues $r_{0,1,2,3,4,5}$ are $5,0,9,8,9,0$. Only $d=5$ needs attention, and each cyclically adjacent pair of residues sums to at least 5, covering $5^2-4^2=9$. Therefore any sharp cardinality envelope of this form gives the triangulation conjecture against arbitrary $A$ for that $B$. All square-root quantities have the right signs: $x\ge5$, $y\ge n-i+2\ge5$.

**An unconditional case: four collinear sites in this six-site setting.** The two sites off their line must lie on opposite sides. If both were on one side, the four collinear sites would be boundary sites, and at least one further site would be a hull vertex, contradicting $b=4$. Translate a central site to zero. Each nonempty row of an arbitrary $X$, taken parallel to that line, has occupancy $h_v$; set $m_v=|(X+B)_v|-h_v$ on all heights, including output-only rows. Then $m_v\ge0$ everywhere, and $m_v\ge3$ at any occupied height by one-dimensional sumset growth. Write $M=\sum_v m_v$. If the other two points have heights $s>0$ and $-q<0$, then $m_{v+s}\ge h_v-h_{v+s}$ and $m_{v-q}\ge h_v-h_{v-q}$. Iterating upwards and downwards until there are no occupied rows gives separately $h_v\le\sum_{w>v}m_w$ and $h_v\le\sum_{w<v}m_w$, including arbitrary real and unequal height steps.

Put $P_v=\sum_{w<v}m_w$. At occupied heights,
$$ h_v\le\min(P_v,M-3-P_v)=(M-3)/2-|P_v+3/2-M/2|.$$
The $r$ values $P_v+3/2$ at successively occupied heights are separated by at least three. Pairing first with last, second with second last, and so on, the sum of their distances from any point is at least $(3/2)\lfloor r^2/2\rfloor$. Consequently
$$ |X|\le r(M-3)/2-\tfrac32\lfloor r^2/2\rfloor\le (M-3)^2/12+3/4 .$$
Squares mod 12 belong to $0,1,4,9$, so the last bound has the same integer floor as $(M-3)^2/12+2/3$, namely $E_6(M)$. Applying the preceding transfer proves the desired full triangulation inequality for all real companions. For example this covers $B=\{\pm(1,0),\pm(0,1),\pm(0,2)\}$; it has no ordinary-pair projection with five heights escaping a seven-term arithmetic progression.

**Triangle, three interiors.** The predicted $E_7(s)=\lfloor(s^2-7s+24)/14\rfloor$ actually fails at arbitrarily large cardinalities for a saturated example. Let $P$ have vertices $(0,0),(1,0),(2,7)$, $B=P\cap\mathbb Z^2$, and $v=(0,1)$. Its other sites are $(1,1),(1,2),(1,3)$, all interior. For $j\ge0$ set $A_j=jB+\{0,v\}$. The integer decomposition property of lattice polygons gives $jB=jP\cap\mathbb Z^2$; more explicitly it follows by decomposing the integer barycentric coordinates in a unimodular triangulation. There are $2j+1$ nonempty consecutive integer $x$ columns: any such $x$ is a sum of $j$ elements of $\{0,1,2\}$, the columns of $B$. Each column of $jB$ is a contiguous vertical interval, so adding $v$ in the union adds one per column. Pick's formula gives
$$ |A_j|=2+7j(j+1)/2,\qquad A_j+B=A_{j+1},\qquad g=7j+7.$$
Thus $E_7(g)=|A_j|-1$, with full dimensional $A_j$ for $j\ge1$. The actual triangulation bound holds. Indeed $A_j$ is all lattice points of $jP+[0,v]$ by the same interval observation. Its normalized double area, equal to $\tau(A_j)$, is $7j^2+4j$ for $j\ge1$. The excess in the squared mixed-gain comparison equals $16$.

Even where the predicted cardinality envelope holds, it does not imply the triangular two-summand bound from just a constant number of extra interior translates. At $d=4$ and $Y=5\pmod7$ the scalar slack above is $-7$. At $d=6$ its negative classes $Y=2,3,5,6\pmod7$ have slacks $-19,-3,-3,-19$. The scalar tuple $(n,i,x,y)=(12,6,16,12)$ satisfies both floor bounds and $y\ge n-i+3$ but misses the desired squared inequality by seven. Thus any universal argument for this case needs additional growth or geometry.

[Exact residue and sumset replay](../../checks/planar-triangulation/six_site_envelopes.py) · [Source conjecture](https://arxiv.org/abs/1812.04117)
