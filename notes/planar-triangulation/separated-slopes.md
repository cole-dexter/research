# Directional triangulation for lattice polygons with separated boundary slopes

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let $A=P\cap\mathbb Z^2$ and $B=Q\cap\mathbb Z^2$ for two full-dimensional lattice polygons. Suppose in some common unimodular coordinates every integer height between the extreme heights of each polygon is occupied. Assume every nonhorizontal boundary edge of $P$ has slope $dx/dy\le m$ and every nonhorizontal edge of $Q$ has slope $dx/dy\ge m$, for some integer $m$. The polygons may be exchanged. If their heights are $r,s$, respectively, then

$$
 \tau(A+B)\ge (1+s/r)\tau(A)+(1+r/s)\tau(B)
          \ge (\sqrt{\tau(A)}+\sqrt{\tau(B)})^2.
$$

Equivalently, in the sheared coordinates $P$ contains the descending diagonal of its axis-aligned bounding rectangle and $Q$ contains the ascending diagonal of its own. Indeed the extreme endpoints of those diagonals are in the polygons; conversely convexity of the left profile and concavity of the right profile give their stated monotonicity from these two extremes. The claim applies to fractional slopes, incomparable normal fans and strictly nested polygons. Missing sums in the interior are allowed. It concerns a regime in which the lower boundary of the geometric Minkowski sum takes the entire first input profile before the second, whereas the upper boundary takes them in reverse order. For interleaved slopes this argument does not prove the sign.

## Exact continuous and lattice expressions

Shear $x\mapsto x-my$ and translate the lowest heights to zero. The real section endpoints $l_i,u_i$ of $P$ are both nonincreasing in height; those of $Q$ are both nondecreasing. We use the same letters at noninteger heights for their continuous piecewise-linear profiles. A split of any fixed total height makes the two ends of the sum section vary monotonically in the same direction. Thus the lower boundary of $P+Q$ follows the lower profiles of $P$ and then $Q$, and the upper boundary follows the upper profiles of $Q$ and then $P$. Write $W_P=u_P(0)-l_P(r)$ and $W_Q=u_Q(s)-l_Q(0)$, the horizontal spans in these sheared coordinates. Integrating the two concatenations yields the exact mixed area

$$
 M=\operatorname{area}(P+Q)-\operatorname{area}(P)-\operatorname{area}(Q)
    =sW_P+rW_Q.
$$

At the integer rows put $I_i=[L_i,U_i]=[\lceil l_i\rceil,\lfloor u_i\rfloor]$ for $P$, and $J_j=[L'_j,U'_j]$ for $Q$, writing the convex integer intervals as real intervals where lengths are used. Their lattice points are the inputs. Put

$$
 a_i=L_{i-1}-U_i\quad(1\le i\le r),\qquad
 b_j=L'_j-U'_{j-1}\quad(1\le j\le s).
$$

On each output row, as the $Q$ index increases, both endpoints of the integer split intervals move nondecreasingly. The first interval starts at the least integer abscissa in the geometric row and the last ends at the greatest: at either end of the admissible split range one term is on an extreme input row with integral endpoints. The gaps between consecutive sum intervals are disjoint. The gap between splits $(i,j-1)$ and $(i-1,j)$ is $(a_i+b_j-1)_+$. Every pair of steps occurs on one row. Hence the number $H$ of unrepresented sites of the geometric sum is exactly

$$
 H=\sum_{i=1}^r\sum_{j=1}^s(a_i+b_j-1)_+ .                       \tag{1}
$$

Every boundary site decomposes by the one-dimensional sum property of full parallel lattice faces. Thus $\tau(A+B)=2\operatorname{area}(P+Q)-2H$ by Pick and the triangulation formula. The required directional comparison is precisely

$$
 H\le s(W_P-\operatorname{area}(P)/r)+r(W_Q-\operatorname{area}(Q)/s).\tag{2}
$$

For comparison, the continuous budget for arbitrary profiles has the exact form

$$
 M-s\operatorname{area}(P)/r-r\operatorname{area}(Q)/s
 =\frac{rs}{2}\int_{\mathbb R}\big[(F^L_P-F^L_Q)^2+(F^U_P-F^U_Q)^2\big]\,dz .
$$

Here each $F$ is the cumulative distribution of its profile slope at a uniformly chosen height in the corresponding polygon. To verify the identity on the lower side, the individual convex slopes are their increasing quantiles and the lower sum slopes are their sorted merger, giving the $r:s$ mixture of the two distributions. The loss in replacing the synchronized split by the minimum is the difference between the integrals of their accumulated slopes. For an increasing quantile $d$ of $X$, $\int_0^1(1-u)d(u)\,du=\mathbb E X/2-\mathbb E|X-X'|/4$ with $X'$ independent: the minimum of two independent uniform arguments has density $2(1-u)$. The linear means cancel in the mixture. The remainder is $rs(2\mathbb E|X-Y|-\mathbb E|X-X'|-\mathbb E|Y-Y'|)/4=rs\int(F_X-F_Y)^2/2$, by writing each absolute difference as the integral of the indicator that a threshold separates the draws. Reflecting the upper boundary gives the other term. Thus (2) compares the total number of holes to a pooled slope discrepancy, which in the separated case reduces to two bounding-rectangle deficits.

## Paying for the gaps

Set $G_P=\sum_i(a_i)_+$ and $N_P=|\{i:a_i>0\}|$. Define $G_Q,N_Q$ analogously using $b_j$. The open gaps $(U_i,L_{i-1})$ of positive length are disjoint, and every real interval $I_k$ avoids every such gap. Both assertions follow by monotonicity of the integer endpoints. The horizontal span of the intervals lies in the horizontal span of $P$. Consequently $U_k-L_k\le W_P-G_P$ for every integer row. The same statements hold with the ordering reversed for $Q$.

The trapezoidal sum of the *real* row widths equals $\operatorname{area}(P)$ because the profiles are affine between successive integer heights. Passing to integer section widths subtracts $r-(d_L+d_R)/2$, with $d_L,d_R$ the lattice lengths of the nonhorizontal left and right boundary chains. To verify it, an edge of height $v$ and lattice length $d$ has $v/d$ equally spaced fractional abscissas, repeated $d$ times along its unit height steps. Their total inward rounding loss is $(v-d)/2$ on either side. The extreme rows and vertex rows incur no fractional loss at their vertex endpoints. Each chain spans height $r$. In particular $d_L,d_R\ge1$. We obtain

$$
 W_P-\operatorname{area}(P)/r \ge G_P-\epsilon_P,
 \qquad 0\le\epsilon_P=1-(d_L+d_R)/(2r)\le1-1/r .              \tag{3}
$$

The left side is also nonnegative by the containing rectangle. The corresponding statements hold for $Q$.

For integers $a,b$, $(a+b-1)_+\le(a-1)_++(b-1)_++\mathbf 1_{a>0}\mathbf 1_{b>0}$. Summing in (1) gives

$$
 H\le sG_P+rG_Q-(sN_P+rN_Q-N_PN_Q).
$$

If both counts are positive then $sN_P+rN_Q-N_PN_Q\ge r+s-1$, since this expression is increasing in each count on $[1,r]\times[1,s]$. Meanwhile $s\epsilon_P+r\epsilon_Q\le s+r-s/r-r/s\le s+r-2$. Thus (2) holds with at least one unit to spare. If only $N_P$ is positive, (1) gives $H\le s(G_P-N_P)$, bounded by the $P$ term on the right of (2) using (3). The case with only $N_Q$ positive is symmetric. When both vanish, $H=0$. In the first two cases the right-hand side of (2) strictly exceeds $H$. In the last case equality in (2) requires each polygon to occupy the full area of its bounding rectangle, and rectangles attain it. Directional equality therefore characterizes the pairs of axis-aligned rectangles in the sheared coordinates. Equality in the original square-root bound further requires that they be positively homothetic.

## A nested example

Use physical coordinates $(y,x)$ in the displayed vertex lists, so the first coordinate is the level. Take $P$ with vertices $(0,0),(700,0),(700,301),(0,1)$ and $Q$ with vertices $(0,0),(21,198),(21,203),(0,5)$. Both have all integer levels occupied, and $Q+(500,1)\subset\operatorname{int}(P)$. In these coordinates the nonconstant slopes are $3/7$ for the upper profile of $P$ and $66/7$ for both profiles of $Q$; the lower profile of $P$ has slope zero. The separating shear $m=1$ works. In the initial coordinates the primitive edge directions of $P$ include $(1,0),(0,1),(7,3)$, and those of $Q$ are $(0,1),(7,66)$. Neither fan admits a primitive vector whose determinants with all its primitive edge directions have absolute value at most one. For $P$ the first two directions limit both components of a candidate to $0,\pm1$ and the third excludes them all except zero. For $Q$, its first component is $0,\pm1$; when nonzero the least absolute value of its determinant with $(7,66)$ is three.

The doubled areas are 211,400 and 210; the mixed area is 142,121. Formula (1) gives 306 actual missing sites, while the right-hand side of (2) is 135,450. The example isolates the new sufficient criterion from the integral-slice condition. It makes no priority claim against other methods for these particular inputs.

## Global versus individual rows

The area in (2) must sometimes be shared across output rows. Fix $q\ge3$, $r=2q-1$ and use $(y,x)$ coordinates as above. Let

$$
 P=\operatorname{conv}\{(0,0),(q-1,0),(r,1),(q,1)\},\qquad Q=\{(y,-x):(y,x)\in P\}.
$$

Every input level is a singleton, with abscissa zero below $q$ and one from $q$ upward in $P$; take the negative abscissas for $Q$. On the output level $r$ the only represented abscissas are $-1,1$, since precisely one summand has height at least $q$. There is one hole. The real section of the geometric sum is $[-1,1]$, while the simultaneous proportional split $y_P=y_Q=r/2$ supplies total real width $2-2/q$: the lower and upper abscissas of $P$ there are $1/(2q)$ and $1-1/(2q)$. Thus the excess of the optimal real section width over the simultaneous section width is only $2/q$ on this row. On the critical unit steps the two wall slopes of $P$ are both $1/q$, and those of $Q$ both $-1/q$. This physical example precludes paying the missing site just from the same row's continuous width excess or either local wall slope difference. The global budget in (2) is $2q$ and pays the hole.

If intermediate levels can be empty, even the global directional budget in these coordinates can fail. For $r\ge5$ take the primitive triangle with vertices $(0,0),(r-1,-1),(r,-1)$ and the unit square. The triangle has just its three vertices and the square has four lattice sites. Their sum contains exactly two lattice sites at each of the five heights $0,1,r-1,r,r+1$. The doubled input areas are $1,2$, the mixed area is $r+1$, and the total boundary has seven sites. Pick's theorem on the output hull gives $r+7$ lattice sites and hence $H=r-3$. But the right-hand side of (2) is only $1-1/(2r)$. The original square-root inequality holds: the triangle count of the actual sum is 11. Thus geometric projection heights cannot universally replace occupied row counts in this stronger directional comparison.

[General adjacent-row estimate](lattice-row-holes.md) · [Original triangulation conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Exact checker](../../checks/planar-triangulation/separated_slopes.py)
