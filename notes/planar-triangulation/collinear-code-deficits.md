# Simultaneous interpolation losses with collinear feasible shifts

**Cole Dexter and GPT 6.2 Astra. Technical note.**

For strictly nested, saturated lattice polygons whose feasible lattice shifts form a line segment, the standard full and interior interpolation estimates can *both* fall arbitrarily far short of the planar triangulation inequality. The actual sums in the construction below fill their Minkowski polygons. The example also bounds what one can prove by successively charging exposed edges of the smaller polygon. It extends the fixed-length construction in [the balanced erosion note](balanced-erosion.md).

Write $A=P\cap\mathbb Z^2$, $B=Q\cap\mathbb Z^2$, $T=2\operatorname{area}(P)$, $t=2\operatorname{area}(Q)$, $s=\sqrt{Tt}$ and $\alpha=(T+t)/2$. Let $n,m$ be the input cardinalities and $i,j$ their interior cardinalities. Write $e$ for the number of lattice translates of $Q$ contained in $P$, and $e_I$ for the number contained in its strict interior. For full lattice supports these counts equal the dimensions of the Laurent-multiple kernels for $A$ and $A_{\mathrm{int}}$, by the Newton product formula. The opposite kernels vanish when $T>t$. The existing [two-code interpolation bound](sparse-restriction.md) reads

$$
\tau(A+B)\ge T+t+1+\min(M,F_0)+\min(M,J_0),\qquad
F_0=n+m-3-e,\quad J_0=\max(i-e_I+m-2,n-e+j-2),
$$

where $M\ge s$ is the normalized mixed area. The expressions $F_0,J_0$ give lower bounds on the two gains. The example measures the losses in those expressions.

## A family with growing losses

Fix $k\ge3$ and an odd integer $N>2k+5$. In counterclockwise order take

$$
\begin{aligned}
P&=\operatorname{conv}\{(0,0),(2N,1),(N,N^2+2)\},\\
Q&=\operatorname{conv}\{(1,1),(2N-1,2),(2N-2,2N+1-k),
                          (N,N^2+2-k),(2,2N-k)\}.
\end{aligned}
$$

The upper slopes of $Q$ from left to right are $2N-k-1$, $N+2/(N-2)$, $-N-1/(N-2)$ and $k+1-2N$. They decrease strictly. All edges of both polygons are primitive: the two with horizontal extent $N-2$ have vertical extents $N(N-2)+2$ and $N(N-2)+1$, and $N$ is odd. Shoelace and Pick give

$$
 n-i=3,\quad m-j=5,\quad T=2N^3+3N,\quad T-t=(4k+8)N-6k.
$$

The feasible shifts are exactly $(0,r)$ for $0\le r\le k$, with strict containment for $0\le r<k$. Indeed the minimum ordinate forces $r\ge-1$. A nonzero horizontal lattice shift carries the apex of $Q$ to a column with upper ordinate at most $N^2+2-N$, forcing $r\le k-N<-1$. At zero horizontal shift the lower edge of $P$ at $x=1$ gives $r\ge0$ and the apex gives $r\le k$. At the maximum shift, the two interior roof breaks of $Q$ at $x=2,2N-2$ have ordinates $2N,2N+1$, strictly below the respective $P$ roofs $2N+4/N,2N+1+2/N$. The two end vertices also remain strictly below the roof. All five vertices at zero shift lie strictly above the lower edge of $P$. Thus the only upper contact occurs at the apex at $r=k$.

Substitution gives $e=k+1$, $e_I=k$ and

$$
                  F_0=\alpha+2-k,\qquad J_0=\alpha+1-k.
$$

Set $N=2k^3+1$. Since $t\ge N^3$, one has

$$
0\le\alpha-s=\frac{(T-t)^2}{4(\alpha+s)}
             \le\frac{2(k+2)^2}{N}<1,\qquad \alpha-s\longrightarrow0.
$$

Both gains lie below $s$, so the mixed-area caps are inactive. The shortfall from the required mixed term $2s$ is $2k-4-2(\alpha-s)>2k-6$. The pairs also satisfy $T/t\to1$ and $n/m\to1$.

## The actual sum

Here is a sufficient condition for saturation that also applies to other filled pairs. Choose unimodular lattice coordinates. Suppose for each input polygon $K=P,Q$ there is a real $\beta_K$ such that $(x,\lfloor\lambda x+\beta_K\rfloor)\in K$ at every integer $x$ of its projection interval, with a common real $\lambda$. Then $A+B=(P+Q)\cap\mathbb Z^2$.

Indeed fix the total integer column $X$. Every integer split contributes an integer interval containing either $\lfloor\lambda X+\beta_P+\beta_Q\rfloor$ or its predecessor, so their union is an interval. The continuous lower and upper extrema over column splits are attained at a breakpoint or endpoint of the piecewise-affine profiles, with one input evaluated at a vertex of the relevant upper or lower hull. Its column and ordinate are integers, as is the other column. Because the latter contains a lattice site, rounding its extremal ordinate inward produces an admissible point. This identifies both ends of the interval of sums with the two rounded geometric extrema. At a vertical side the appropriate endpoint vertex gives the same argument.

For the displayed polygons take $\lambda=1/(2N)$, $\beta_P=1-\lambda/2$, $\beta_Q=2-3\lambda/2$. These floors are $0$ at $x=0$ and $1$ elsewhere for $P$, and $1$ at $x=1$ and $2$ elsewhere for $Q$. They are the rounded lower profiles. The first and last inner integer columns have upper ordinates greater than two, and concavity covers all columns between them. The two extreme columns contain their vertices. Hence the sum is saturated. By Pick and continuous Brunn–Minkowski, $\sqrt{\tau(A+B)}\ge\sqrt T+\sqrt t$ for every member of the family. [Original triangulation conjecture](https://doi.org/10.1007/s00454-019-00131-9)

The actual surplus can be computed exactly. The three primitive outward normals of $P$ in its stated cyclic order are $(1,-2N)$, $(N^2+1,N)$ and $(-N^2-2,N)$. Their maximizing vertices on $Q$ are $(1,1)$ for the first and $(N,N^2+2-k)$ for the last two, by the roof slopes above and the slope $1/(2N-2)$ of the lower edge. Every edge of $P$ has lattice length one. Summing the three support heights gives the normalized mixed area

$$
 M=2N^3+(1-2k)N+1=\alpha+2N-3k+1.
$$

Saturation therefore gives $\tau(A+B)=T+t+2M$ exactly. The original inequality holds here with excess $2(M-s)=4N-6k+2+2(\alpha-s)$, even as both interpolation bounds lose $k-O(1)$.

## Limitation of exposed-edge charges

Put $v=(0,1)$. Let $R=Q+[0,k]v\subset P$, $w=2N-2$ and $h=|P_{\mathbb Z}|-|R_{\mathbb Z}|$, where $K_{\mathbb Z}=K\cap\mathbb Z^2$. The width $w$ gives $2\operatorname{area}(R)=t+2kw$ and the segment adds $2k$ boundary units. Pick gives $h=4N-2k-1$ and

$$
 |(R+Q)_{\mathbb Z}|-|R_{\mathbb Z}|-|Q_{\mathbb Z}|+1=t+kw,
 \qquad s-(t+kw)=h+k+1-(\alpha-s).
$$

For saturated inputs the boundary sites of the arithmetic sum fill every geometric face, since the sum of two full integer intervals on parallel lattice lines is full. Their count is the sum of the two input boundary counts. Thus the actual cardinal gain $|A+B|-n-m+1$ needs to reach $s$.

Consider adding the $h$ remaining input sites one at a time, starting with $R_{\mathbb Z}$. The following rule counts some new sums when a point $a$ enters strictly outside the current convex hull $K$. Charge all $a+b$ with $b$ exposed on $Q$ by some normal $u$ satisfying $u\cdot a>h_K(u)$, where $h_K$ is the support function. These sums are outside $K+Q$. Such normals form an open arc, since $K$ is full dimensional. The exposed vertices and edges of $Q$ along this arc form a chain. Their number of lattice sites is at most one plus the sum of the lattice lengths of the edges whose own normals occur in the arc: if the arc exposes all of $Q$'s boundary, the possible endpoint repetition can only lower the count. A site inside $K$ has no such normal. After subtracting one per added input site to compute the cardinal gain, the total increment given by this rule is therefore at most the number of strict $Q$-wall support records, counted with lattice edge lengths. Each edge here has length one. Even granting the entire geometric lattice sum at the starting polygon, the following estimate bounds this rule for every order:

$$
                   \#\{\text{strict wall records}\}\le h+20.
$$

To see this, an occurrence of a record at $a$ requires violation of the corresponding wall support for the *initial* $R$. All but at most five points of $P_{\mathbb Z}\setminus R_{\mathbb Z}$ violate at most one of the five $Q$ walls. The two points at $x=0,2N$ may be exceptional. For $2\le x\le 2N-2$ every missing lower point is at ordinate one, below only the bottom wall. On $2\le x\le N$ the upper profiles of $P,R$ are respectively $Nx+2x/N$ and $Nx+2(x-2)/(N-2)$. Their floors differ by one only at $x=(N+1)/2$. On the other half, with $z=2N-x$, the profiles are $1+Nz+z/N$ and $1+Nz+(z-2)/(N-2)$; their floors agree for $2\le z\le N$. This leaves only one possible exceptional upper point on these inner columns. At $x=1$ the upper points beyond $R$ can violate the steep left end wall. Only the top one, at ordinate $N$, also exceeds the adjacent wall's extrapolated height $N-2/(N-2)$. At $x=2N-1$ the reflected statement uses height $N+1-1/(N-2)$ and highest ordinate $N+1$. The two opposite roof walls at either end extrapolate above the central apex. The extra lower point at $x=2N-1$ violates only the bottom wall. This exhausts the exterior sites. Each of the five exceptions increases the incidence bound by at most four, as claimed.

For $N=2k^3+1$, the resulting maximum credited gain $t+kw+h+20$ falls below $s$ by at least $k-19-(\alpha-s)$, which grows without bound. This statement concerns only new sums charged through exposed faces as specified above. Additional sums with witnesses inside a supporting half-plane, including those furnished by the interval argument, are available in the actual sumset.

The [exact replay](../../checks/planar-triangulation/collinear_code_deficits.py) checks both gain formulas, the two sets of shifts, actual sumset saturation and the upper estimate on exposed-face records for 42 parameter pairs. The unbounded losses follow from the formulas, independently of the finite checks.
