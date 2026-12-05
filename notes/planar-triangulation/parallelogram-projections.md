# Projection gaps for a saturated parallelogram and an arbitrary companion

**Cole Dexter and GPT 6.2 Astra. research note, December 2, 2026.**

Let $u,v$ be primitive vectors of a planar lattice $\Lambda$, and let $d=|\det_\Lambda(u,v)|$. Fix positive integers $h,k$ and take all lattice sites
$$
 B=\bigl([0,h]u+[0,k]v\bigr)\cap\Lambda .
$$
For a finite noncollinear lattice set $A$, let $r+1$ be its number of occupied lines parallel to $u$, and $s+1$ its number parallel to $v$. Then the Matolcsi–Ruzsa triangulation inequality holds provided
$$
 h,k\ge3,\qquad r,s\ge40d^3 . \tag{1}
$$
With $h,k\ge2$ the same conclusion holds for $r,s\ge160d^3$, as shown below. Neither the locations of the occupied lines nor the sites on them are constrained. In particular the input hull can have different edge directions from the parallelogram and can have arbitrarily many holes. The same conclusion holds for a finite real companion satisfying (1): if its sites lie in more than one coset of $\Lambda$, the shared-difference theorem already proves the inequality; otherwise translate it into $\Lambda$. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Shared-difference reduction](shared-difference-rigidity.md)

A second criterion below works for every $h,k\ge1$ without a lower bound on $r,s$. It uses the distribution of the occupied projection levels in residue classes.

## Projection coordinates and weights

Choose orientation so $\det_\Lambda(u,v)=d>0$. Write $x(z)=\det_\Lambda(u,z)$ and $y(z)=\det_\Lambda(z,v)$. Both primitive height maps take all integer values on $\Lambda$. Their joint image is an index-$d$ sublattice of $\mathbb Z^2$ containing $d\mathbb Z^2$. Its residues are the graph $y\equiv c x\pmod d$ for a unit $c$: the quotient has $d$ points and each coordinate projection is onto. In these coordinates $u=(0,d)$ and $v=(d,0)$.

Write $X=x(A)$, $Y=y(A)$, and let $p$ be the number of residues occurring in $X$. The same number occurs in $Y$. On either set of occupied levels, give the two extreme levels weight $1/2$ and all others weight one. Call the resulting masses in residue $i$ respectively $X_i,Y_i$, so $\sum X_i=r$, $\sum Y_i=s$. With $T=\tau(A)$, we have
$$
 T/2\le \sum_{i\bmod d} X_iY_{ci}. \tag{2}
$$
For the proof use product weights on the occupied sites. All sites meeting the bounding rectangle lie on the convex hull boundary. If $b$ is the number of occupied hull boundary sites, $b_0$ the number on that rectangle and $q$ the number of its occupied corners, the total product weight minus $\tau(A)/2$ equals $1+(b-b_0)/2-q/4\ge0$. Filling all admissible pairs from $X\times Y$ gives the right side of (2).

## A physical lower bound

For a sequence of occupied integer levels $X=\{x_0<\cdots<x_r\}$ set
$$
 E_x=\sum_{j=1}^{r}\bigl(\min(x_j-x_{j-1},d+1)-1\bigr),
$$
and define $E_y$ similarly. The core $D=([0,1]u+[0,1]v)\cap\Lambda$ has in either normal coordinate precisely the levels $0,\ldots,d$. From the overlapping integer intervals of length $d+1$,
$$
 |x(A+D)|-1=r+d+E_x,\qquad |y(A+D)|-1=s+d+E_y. \tag{3}
$$
There is an exact sumset decomposition
$$
 B=D+\{0,\ldots,h-1\}u+\{0,\ldots,k-1\}v .
$$
Indeed, in coordinates along the two full primitive side vectors, a site of the large rectangle has a fractional representative in the unit square. On each integral axis use endpoint one exactly when the index is at the far end of the large rectangle; use zero at other integral indices. The remaining vector is an allowable sum of the two segment multiples.

For a noncollinear set with $l+1$ occupied lines in a direction $w$, adding $\{0,\ldots,j\}w$ increases its triangle count by at least $2jl$. On each occupied line the site count increases by at least $j$ by the one-dimensional sum bound. The two supporting lines have boundary weight one. On every other line the two geometrical section endpoints are occupied after the extrusion exactly when the corresponding endpoint was occupied before it, and all extra sites have weight two. [Directional segment estimate](three-direction-hexagon.md#directional-growth-from-a-segment)

The corners of $D$ form the sum $\{0,u\}+\{0,v\}$. After adding $\{0,u\}$, the number of $y$-levels grows by at least $p$ because $y(u)=d$ and each of the $p$ residue classes grows by at least one. The four corners have the same convex hull as $D$, so inserting the remaining $D$-sums can only increase the triangle count. Thus
$$
 \tau(A+D)\ge T+2r+2s+2p .
$$
Now add the remaining two segments using (3). The $y$-levels of $A+D$ occupy all $d$ residues, so adding the $h-1$ steps along $u$ raises their count by at least $d(h-1)$. Since $\tau(B)=2dhk$ by Pick's theorem, this gives
$$
 \frac{\tau(A+B)-T-2dhk}{2}
 \ge hr+ks+(h-1)E_x+(k-1)E_y-(d-p). \tag{4}
$$
In particular, for **all positive lengths**, if $p=d$ and
$$
 d\sum_i X_iY_{ci}\le rs, \tag{5}
$$
the right side of (4) is at least $2\sqrt{hkrs}\ge\sqrt{2dhkT}$. This includes every pair of profiles with nonpositive covariance, in particular any uniform marginal. When an axis occupies consecutive levels of span divisible by $d$, its half-endpoint profile is uniform.

## Proof for large projection counts

Put $V=d\sum_i X_iY_{ci}-rs$. Replace each successive positive $x$ gap by its smallest positive representative modulo $d$, in $\{1,\ldots,d\}$. This preserves the residues and the weights and puts the compressed levels in an interval of length at most $r+E_x$. One residue can occur at most $(r+E_x)/d+1$ times. Thus
$$
 V\le\min\{s(E_x+d),\,r(E_y+d),\,2d(E_x+d)(E_y+d)\}. \tag{6}
$$
For the first estimate use the coordinatewise bound for $X_i$ and sum the $Y_i$. The second is symmetric. For the third, each $X_i-r/d$ is at most $(E_x+d)/d$, so the sum of all positive deviations is at most $E_x+d$ and the sum of absolute deviations is at most twice this. The absolute value of any $Y_i-s/d$ is at most $E_y+d$ by the same zero-sum argument. Multiply and sum, using $V=d\sum(X_i-r/d)(Y_{ci}-s/d)$.

Suppose (1) holds. If both $E_x,E_y\ge4d$, the first two estimates in (6) imply
$$
 V\le(5/4)\min(sE_x,rE_y)\le(5/8)(sE_x+rE_y).
$$
Otherwise, if the two gaps are not both zero, label the axis with smaller gap $x$. Then $E_x\le4d$, $E_y\ge1$. The third bound gives $V\le20d^3 E_y\le rE_y/2$, which gives the same estimate. This includes exactly one zero gap.

If $p<d$, the compressed $x$ interval of length at least $r$ misses an entire residue. At least $\lfloor r/d\rfloor$ of its integer positions are absent, and their number is at most $E_x$. In particular $E_x\ge8d$. The loss $d-p$ in (4) is therefore at most $E_x/8$. For $h\ge3$,
$$
 (h-1)E_x-(d-p)\ge (5h/8)E_x.
$$
This also holds for $p=d$ without a loss, and $k-1\ge5k/8$. Combining (2) and (6) yields
$$
 dT/2\le rs+(5/8)(sE_x+rE_y)
 \le (r+5E_x/8)(s+5E_y/8).
$$
Apply the arithmetic–geometric mean inequality to $h(r+5E_x/8)+k(s+5E_y/8)$ in (4).

If $E_x=E_y=0$, both coordinate projections are consecutive integer intervals. They include all residues since $r,s\ge d$. The actual hull lies in a rectangle of Euclidean area $rs$ in projection coordinates, and every triangle with vertices in the index-$d$ image lattice has area at least $d/2$. Consequently $dT/2\le rs$ directly. Formula (4) again proves the sign.

## Allowing a side of lattice length two

Take $h,k\ge2$ and $r,s\ge160d^3$. Write $e=E_x$, $f=E_y$, $L=se+rf$, $V=d\sum_iX_iY_{ci}-rs$. As before, $e=f=0$ is immediate from the area of the true bounding rectangle.

First suppose $p=d$. It suffices to prove $V\le L/2+ef/4$ because $(r+e/2)(s+f/2)=rs+L/2+ef/4$ and both segment coefficients retain at least one half of the gap. If either gap is less than $4d$, the small-gap argument of the preceding proof gives $V\le L/2$. Otherwise (6) implies both
$$
 V\le L/2+d(s+r)/2,\qquad V\le(25d/8)ef .
$$
If $ef\le 4L/(25d)$ the second bound is at most $L/2$. If $ef>4L/(25d)$, division by $ef$ gives $r/e+s/f<25d/4$. Thus $ef>16rs/(625d^2)$. The hypothesis on $r,s$ implies $rs/(r+s)\ge80d^3$, hence $ef>2d(r+s)$ and the first bound proves the claim.

Now suppose $p<d$. Each compressed projection interval skips a whole residue. Hence $e\ge\lfloor r/d\rfloor\ge r/(2d)$ and $f\ge s/(2d)$, since $r,s\ge 2d$. In particular $e\ge2d$. Absorb the loss $d-p$ in (4) into its first term, using $h\ge2$:
$$
 h r+k s+(h-1)e+(k-1)f-(d-p)
 \ \ge\ h(r+e/2-d/2)+k(s+f/2).
$$
Both terms in parentheses are positive. Their product is at least
$$
 rs+L/2+ef/4-ds/2-df/4
 \ \ge\ rs+L/2+ef/8-ds/2.
$$
Moreover $ef\ge rs/(4d^2)\ge4d(r+2s)$: the last inequality follows from $1/s+2/r\le3/(160d^3)<1/(16d^3)$. Consequently the product is at least $rs+L/2+d(r+s)/2$, which bounds $rs+V$ by (6). Apply (2) and the arithmetic–geometric mean inequality to finish.

## Scope and a family with positive covariance

The determinant-two case already follows, without any projection-count hypothesis, from the earlier single-summand boundary-row theorem. Its primitive vectors have lattice normal form $(1,0),(1,2)$, so slicing at each integral first coordinate cuts both hull endpoints at occupied lattice sites. The same argument applies whenever the normal-form parameter is congruent to $1$ or $-1$ modulo $d$. The estimates (2)–(4) record additional mixed growth along the two side directions. [Earlier boundary-row theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition)

For a different example take $\Lambda'=\{(x,y)\in\mathbb Z^2:y\equiv2x\pmod5\}$ in the projection plane. Use primitive sides $(0,5),(5,0)$ and $B=[0,5H]^2\cap\Lambda'$. Let $N=4H$, take the vertices $(1,2),(5N+1,2),(1,5N+2)$, and add every lattice site strictly inside this triangle whose $x$-coordinate is nonzero modulo five. This $A$ omits a full residue, has three occupied boundary sites and has $r,s=4N+O(1)$ as $H$ grows. For example, every nonzero residue level more than five units below its upper coordinate extreme and above its lower extreme contains an interior point by the five-periodic fiber rule. Each occupied nonzero residue has $N+O(1)$ levels on both axes, so $V=4N^2+O(N)>0$. Theorem (1) applies for all sufficiently large $H$. The triangle and square have different shapes, contain arbitrarily many occupied interiors and have comparable triangulation counts ($T=4N^2+O(N)$, $\tau(B)=10H^2$).

The triangle is not boundary-tight in any direction: an interior point creates an intermediate line, and its two distinct boundary endpoints together with the two extremes would require at least four occupied boundary points. For $B$, the values of a lattice normal on $(5,0),(0,5)$ are integers $a,b$ with $a+2b\equiv0\bmod5$. Every nonzero such pair has $|a|+|b|\ge3$, so this square's intrinsic lattice width is at least $3H$. Every real direction therefore has at least $3H+1$ occupied levels. Boundary tightness would require at least $6H$ boundary sites, whereas $B$ has $4H$. [Minimum occupied projection theorem](minimum-occupied-direction.md)

The analytic conclusions use the displayed proofs for every indicated parameter. The integer replay tests 224 physical sumsets independently of the growth proof. For the displayed family at $H=320$, direct fiber counts give $(T,\tau(B),r,s,E_x,E_y)=(6{,}551{,}043,1{,}024{,}000,5118,5118,1282,1282)$ without enumerating its large sumset. Run `python -B checks/planar-triangulation/parallelogram_projections.py` from the repository root. [Reproducibility checker](../../checks/planar-triangulation/parallelogram_projections.py)
