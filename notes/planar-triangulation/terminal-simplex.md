# Terminal interpolation for the unimodular triangle and its double

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Write $D_k=\{(x,y)\in\mathbb Z_{\ge0}^2:x+y\le k\}$ and $X(F,S)=(\tau(F+S)-\tau(F)-\tau(S))/2$, with $\tau=0$ on nonempty point or segment supports. Let $S$ be any finite planar configuration with nonempty strict interior site set $S'$. For $k=1,2$, $H=D_k$, $s=\tau(H)=k^2$, we prove
$$
 X(H,S)X(H,S')\ \ge\ s(2|S'|-2).
$$
Together with the endpoint bounds $X(H,U)\ge\sqrt{s\tau(U)}$, this proves the full fractional terminal inequality for $H$, including degenerate $S'$. An invertible affine change of coordinates, with separate translations for the two summands, gives the same result for every image of these configurations. The written proof allows arbitrary real coordinates in the companion. In particular it covers all six sites of twice the unimodular triangle in its own difference lattice.

## A path that switches rows at one site level

Take any nonempty finite $U\subset\mathbb R^2$. Let $0,\ldots,r$ index its distinct horizontal rows in increasing height and $u_i=|U_i|-1$. For every $k\ge1$,
$$
               X(D_k,U)\ \ge\ k(j+u_j),\qquad 0\le j\le r.                  \tag{1}
$$
The rows $p=0,\ldots,k$ of $D_k$ have widths $k-p$ (number of sites less one) and both endpoints of each hull slice are occupied. Write $u(i)$ for the piecewise linear interpolation of the $u_i$. For a planar support with at least two rows the triangle count is twice the trapezoidal integral of the widths, plus the number of missing left and right hull endpoints at intermediate rows. Indeed an extreme row contributes $|U_i|-1$ and each intermediate row contributes $2(|U_i|-1)+d_i$, where $d_i$ is the count of missing endpoints. An oblique or vertical segment has singleton rows, triangle count zero, and we give these rows zero marks.

Fix $j$. Starting at $(0,0)$ in the index grid $(i,p)$, increase $i$ from 0 to $j$, then increase $p$ from 0 to $k$, and end by increasing $i$ to $r$. The selected sum levels have strictly increasing physical heights, with the bottom and top included. At each visited pair the actual sum row contains $U_i+(D_k)_p$, with at least $u_i+k-p+1$ sites by ordered addition. Every mark on $U_i$ can also be charged at this row. For a missing left endpoint, the leftmost point of the partial sum lies strictly to the right of the sum-hull endpoint at this height. Either the latter is missing too, or it is an additional site strictly to the left of the partial sum. The right-side count uses a disjoint additional site when necessary. Skipped rows have nonnegative contribution. These are the same local charges as in the [arbitrary-height directional bound](../arxiv-1812.04117.md#a-sufficient-geometric-condition).

When $r>0$, sum the trapezoidal lower bounds along the path. Its $i$-steps contribute $2\int_0^r u(i)\,di+2kj$. Its $p$-steps contribute $2ku_j+2\int_0^k(k-p)\,dp=2ku_j+k^2$. Every marked row of $U$ is used at least once. Since $\tau(D_k)=k^2$, subtracting the two individual triangle counts proves (1). For a single horizontal row ($r=0$), the sum has the $k+1$ rows of $D_k$ shifted vertically. Their widths are at least $u_0+k-p$. The trapezoidal bound is $2ku_0+k^2$, which proves (1) for this case as well.

Consequently $z=X(D_k,U)/k$ is nonnegative, $r\le z$ and
$$
  2|U| \ \le\ (r+1)(2z+2-r)\ \le\ (z+1)(z+2).                             \tag{2}
$$
Indeed $|U_j|\le z+1-j$, and the difference in the second comparison is $(z-r)(z-r+1)$.

## The fractional inequality

Apply (2) to $U=S'$, put $z=X(D_k,S')/k$, and write $N=|S'|$. Removing the occupied boundary of $S$ gives $X(D_k,S)-X(D_k,S')\ge b(D_k)=3k$. To see this, set $C=D_k+S$, $C'=D_k+S'$. All of $C'$ is in the strict interior of $C$. With $b$ the number of occupied boundary sites (or $2(|U|-1)$ for a point or segment), the identity $\tau(U)=2|U|-b(U)-2$ gives
$$
2[X(D_k,S)-X(D_k,S')]
 =b(C)+b(C')-b(S)-b(S')+2(|C_{\rm int}|-|C'|).
$$
The boundary count is superadditive under addition: sum the one-dimensional face bounds $|F+G|-1\ge(|F|-1)+(|G|-1)$ over directed edges of the sum. A segment of $n$ sites contributes $n-1$ in each of its two opposite normal directions; a singleton contributes zero. The claimed decrease follows. Therefore
$$
 X(D_k,S)X(D_k,S')\ \ge\ k^2 z(z+3)\ \ge\ k^2(2N-2).
$$
This product bound actually holds for every $k\ge1$. Among the full $D_k$ only $k=1,2$ have solely boundary sites. The directional bound gives the endpoint squares in both planar cases, and (1) gives nonnegativity for degenerate successors. Multiplying the endpoint estimates by $(1-f)^2,f^2$ and the product estimate by $2f(1-f)$ proves, at every $f\in[0,1]$,
$$
  [(1-f)X(D_k,S)+fX(D_k,S')]^2\ge k^2[(1-f)^2\tau(S)+2f(1-f)(2N-2)+f^2\tau(S')].
$$
It is sharp on $S=D_{h+3}$ for $h\ge 0$ because $S'=(1,1)+D_h$ and all the physical sums are again full triangles. The original arbitrary-support conjecture has additional configurations outside this result. [Exact physical examples](../../checks/planar-triangulation/terminal_simplex.py) · [Original conjecture and iterated triangle comparison](https://arxiv.org/abs/1812.04117)
