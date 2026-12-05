# The six-site triangulation inequality in difference rank at least three

Technical note, December 2, 2026. Cole Dexter and GPT 6.2 Astra.

**Theorem.** Let $B\subset\mathbb R^2$ have six sites spanning the plane and at least two occupied sites strictly inside its convex hull. Suppose that $\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}(B-B)\ge3$. For every finite noncollinear $A\subset\mathbb R^2$,
$$\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)},\qquad \tau(U)=|U|+I(U)-2.$$
Here $I(U)$ counts the occupied interior sites. The two possibilities are $(I(B),\tau(B))=(2,6),(3,7)$. Combined with the earlier one-interior and at-most-nine boundary-site results, this proves the conjecture for every six-site summand of rational difference rank at least three. Any six-site counterexample must therefore have intrinsic rational rank two, and both summands must have at least two occupied interior sites (for the boundary-companion case see the last paragraph). No growth envelope of strength $\tau(B)$ is claimed for every nonspanning test set.

**The two cardinality estimates.** For a finite nonempty $S$ write $m=|S|$ and $g(S)=|S+B|-m$. Translate $B$ to contain zero. Its difference group $H\simeq\mathbb Z^d$ has $d\ge3$ and $B$ spans $\mathbb R^d$ in its lattice coordinates. Translate the finitely many occupied $H$-cosets of $S$ into $H$ sufficiently far apart to keep all their $B$ enlargements disjoint. When $d>3$ choose a rational linear map to $\mathbb R^3$ preserving the independence of three lattice-linearly independent $B$ differences and separating the finite set of resulting sums. The excluded matrices form a finite union of proper algebraic sets, so such a map exists; a common scaling clears denominators. The projected fixed summand has six sites, full dimension three, and the two cardinalities are unchanged. We apply this argument separately to any nonempty $S$, including the interior of $A$. Interior assertions themselves always take place in the original plane.

Gardner–Gronchi Theorem 6.6 in dimension three gives $|S+B|^{1/3}\ge m^{1/3}+((6-3)/3!)^{1/3}=m^{1/3}+2^{-1/3}$. For $m\ge16$,
$$
 g(S)\ge 3\,2^{-1/3}m^{2/3}+3\,2^{-2/3}m^{1/3}+1/2
 \ge\sqrt{14m}+7/2 .
$$
The first term dominates the square root since $3^6m\ge4\cdot14^3$, true at $m=16$ and thereafter. The last two terms give at least $7/2$ already for $m\ge4$. Thus $m\le F_7(g(S))$, $F_7(z)=1+z(z-7)/14$. The inequalities here concern arbitrary finite sets in the lifted model, including collinear sets.

For small $m$ we instead use Gardner–Gronchi Theorem 5.1. Let $D_m$ be the first $m$ nonnegative lattice points in dimension three in the order of increasing $x+3(y+z)$, ties resolved by descending lexicographic order of $(x,y,z)$. Then
$$g(S)\ge G(m):=|D_m+D_6|-m,\quad D_6=\{0,e_1,2e_1,3e_1,e_2,e_3\},\qquad G(0)=0.$$
[R. J. Gardner and P. Gronchi, *A Brunn–Minkowski inequality for the integer lattice*, Trans. Amer. Math. Soc. 353 (2001), Theorems 5.1 and 6.6](https://doi.org/10.1090/S0002-9947-01-02763-5).

**Interior estimates.** Set $n=|A|$, $i=I(A)$, $x=|A+B|-n$, $y=I(A+B)-i$, $k=I(B)$. All sites of $A_{\rm int}+B$ and $A+B_{\rm int}$ lie in the interior of the sum hull. Hence $x\ge G(n)$ and $y\ge G(i)$. For $k=2$, the second sum has at least $n+2$ sites: each occupied line parallel to the difference of the two shifts gives one extra point, and there are at least two such lines. For $k=3$, this sum has at least $n+3$ sites if $n=3$ and at least $n+4$ if $n\ge4$. If the interior triple is collinear, its three translates contribute at least two extra sites on each of two or more occupied lines. Otherwise it forms a triangle $T$. The ordinary triangular shadow bound $n\le\binom{g_T}{2}$ for $g_T=|A+T|-n$ implies the assertion. Equivalently apply Gardner–Gronchi Theorem 5.1 in the intrinsic two-dimensional lattice of $T$, packing cosets as above. For $n=3$ the first three lattice sites are $0,e_1,e_2$ and their shadow has six sites. For $n\ge4$ one may use the triangular shadow bound just stated: order by increasing total degree and, within each degree, decreasing first coordinate. At sizes $n=\binom{j+1}{2}$ this segment fills all degrees below $j$ and its growth is $j+1$. Adding any nonempty proper prefix of the degree-$j$ row increases the growth to $j+2$, by adding one more point than the prefix length in degree $j+1$. This proves the bound at every size, with no assumption on the original $A$ relative to the triangle's lattice.

**All $n\ge32$.** We actually obtain the mixed gain for the larger target $t=7$ in this range for both choices of $k$. We have $n\le F_7(x)$. If $i\ge16$, apply the same growth bound to $A_{\rm int}$ to obtain $i\le F_7(y)$, using monotonicity above $7/2$. If $i\le15$, then $y\ge n-i+2\ge19$, and $F_7(19)>15$. Let $x'=\min(x,y+7)$, $y'=\min(y,x')$. From $F_7(y+7)=F_7(y)+y$ and $n\le i+y$ one gets $n\le F_7(x')$; from $i\le n$ one gets $i\le F_7(y')$. Now $0\le x'-y'\le7$, and all squared comparisons have nonnegative square-root side because $x,y\ge5$. It follows that
$$
 28(n+i-2)\le28(F_7(x')+F_7(y')-2)
 =(x'+y'-7)^2+(x'-y')^2-49
 \le(x+y-7)^2 .
$$
As $x+y=\tau(A+B)-\tau(A)$, this suffices.

**All $3\le n\le31$.** Form $G(1),\ldots,G(31)$ by explicit integer sumsets. For each of the two interior counts $k$ and all $0\le i\le n-3$, the lower bound
$$
 M=G(n)+\max\{G(i),n-i+h\}- (4+k),\qquad
 h=\begin{cases}2&k=2,\\3&k=3,\ n=3,\\4&k=3,\ n\ge4\end{cases}
$$
satisfies $M\ge0$ and $M^2\ge4(4+k)(n+i-2)$. The [standard-library checker](../../checks/planar-triangulation/six_site_rank.py) verifies all $435$ pairs for each value of $k$, with no exceptions. The independent cardinality estimates above show why replacing the physical quantities by these lower bounds is valid.

**Boundary companions, all rational ranks.** Suppose $I(A)=0$ and $B$ has $k=2$ or $3$ occupied interior sites. The rational difference rank of a noncollinear $B$ is at least two. Pack cosets and project to dimension two, keeping two independent differences of $B$ and separating the finitely many sum sites, exactly as in the three-dimensional argument. Now Gardner–Gronchi Theorem 6.6 gives $|A+B|^{1/2}\ge\sqrt n+\sqrt{(6-2)/2!}$, so $x\ge 2+\sqrt{8n}$. For $n\ge10$ put $u=\sqrt{n-2}\ge\sqrt8$. Since $y\ge n+2$, we have
$$x+y-7\ge u^2-1+2\sqrt2\,u\ge 2\sqrt7\,u.$$
Indeed $u-1/u\ge\sqrt8-1/\sqrt8=7/(2\sqrt2)>2\sqrt7-2\sqrt2$, the last comparison following from $15^2>224$. For $3\le n\le9$, take the integer bound $x\ge2+\lceil\sqrt{8n}\rceil$ together with $y\ge n+h$ from the interior estimates. The same checker verifies the resulting fourteen integer inequalities for both values of $k$. Thus boundary companions of every size and rational rank satisfy the source inequality. Companions with exactly one occupied interior site are previously covered by symmetry. [Five-point predecessor and sources](five-point-rank-three-audit.md) · [Earlier one-interior theorem](https://github.com/cole-dexter/research/blob/1de7aa65836b243d0ec3876adab68c4260c17b10/notes/planar-triangulation/one-interior.md) · [Earlier small boundary summands](https://github.com/cole-dexter/research/blob/1de7aa65836b243d0ec3876adab68c4260c17b10/notes/planar-triangulation/small-boundary.md)
