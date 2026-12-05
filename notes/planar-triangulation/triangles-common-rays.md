# The triangulation inequality for lattice triangles with two common side directions

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

Let $u,v$ be primitive vectors in a planar lattice, with $d=|\det(u,v)|>0$ in lattice units. In coordinates based on $u,v$, let $P$ have vertices $(0,0),(A,0),(0,B)$ and let $Q$ have vertices $(0,0),(C,0),(0,D)$, where all four intercepts are positive integers. Translations of the input sets are allowed independently. Write $P_\Lambda=P\cap\Lambda$ and likewise for $Q$. Then
$$
                    \tau(P_\Lambda+Q_\Lambda)\ge d(A+C)(B+D).       \tag{1}
$$
Thus the original planar triangulation inequality holds for all such pairs, with equality exactly for positively homothetic triangles. The right side of (1) is the normalized area of the triangle on the two summed intercepts. That triangle can itself contain missing sum sites.

The lattice index and the four side lengths are arbitrary. The proof counts missing sites even when there are empty slices or incomparable normal fans. The earlier saturated homothetic examples and the normal-fan refinement theorem already give complete lattice addition in their respective settings. The argument below includes different inclinations on the side opposite the shared corner. Additional applications to triangles with no parallel sides follow in the final section. [Original conjecture and earlier cases](https://arxiv.org/abs/1812.04117) · [Haase–Nill–Paffenholz–Santos, Theorem 1.1](https://arxiv.org/abs/0711.4393)

## The rectangle containing all holes

In the chosen coordinates the lattice contains $\mathbb Z^2$ with index $d$, and the two coordinate axes have primitive step one. Let $H$ count the lattice sites of $P+Q$ absent from $P_\Lambda+Q_\Lambda$. Every lattice site on the boundary of a Minkowski sum of two filled lattice polygons is represented. On each exposed edge one adds two complete intervals of sites of the primitive boundary lattice, allowing a singleton. Pick's theorem and Euler's formula therefore subtract two triangles for every hole.

First let $BC>AD$, after interchanging inputs or axes as necessary, and write $\Delta=BC-AD$. The upper boundary of the sum goes from $(0,B+D)$ to $(C,B)$ to $(A+C,0)$. The polygon is the union of $(0,B)+Q$, $(C,0)+P$, and $[0,C]\times[0,B]$, with disjoint interiors. Both translated triangles are filled. The normalized doubled area of the whole sum is $d(AB+CD+2BC)$. Thus (1) is equivalent to $2H\le d\Delta$. The four sides of the intervening rectangle are represented on their lattice sites: two are on the overall boundary and the others on translated triangles.

When $BC=AD$ the triangles are positive integer dilates of a common lattice triangle, by writing the intercept pair in lowest terms. Every lattice polygon has the integer decomposition property. To see this, triangulate its full lattice point set, use Pick to obtain unimodular triangles, and split the integral barycentric coordinates of each point in the dilation of one such triangle. Grouping the resulting sites into two prescribed numbers of summands gives complete lattice addition in the homothetic case.

## Ordered intercepts

Suppose the intercepts on both axes are weakly ordered. Interchange the triangles and axes to arrange $A\ge C$, $B\ge D$ and $\Delta>0$. In particular $B>D$. For a hole $(X,Y)$ in the open rectangle write $x=C-X$, $y=B-Y$. If $Y\le D$, the site lies in $[0,C]\times[0,D]\subseteq2Q$. The integer decomposition property of $Q$ and $Q\subseteq P$ represent it. If $Y>D$ and $Bx+Ay\ge\Delta$, then $(X,Y-D)\in P$, again giving a representation. It follows that every hole maps to a lattice point with
$$
                 x,y>0,\qquad Bx+Ay<\Delta .
$$
These sites are strictly inside the lattice triangle with intercepts $\lceil\Delta/B\rceil,\lceil\Delta/A\rceil$. We claim their product is at most $\Delta$. If $A=C$, then $\Delta/A=B-D$ is integral and $\lceil\Delta/B\rceil\le A$. Otherwise $C\le A-1$ and $D\ge1$ give $1\le\Delta\le AB-A-B$. Now
$$
 (\Delta+A-1)(\Delta+B-1)-AB\Delta
        =(\Delta-1)(\Delta-(A-1)(B-1))\le0.
$$
Divide by $AB$ to obtain the ceiling-product bound. The triangle has at least three boundary sites, so Pick gives $2H\le d\Delta-1$.

## Crossed intercepts

The remaining strictly crossed order with $\Delta>0$ is $C>A$, $B>D$. Every site of the rectangle in the zero residue modulo $\mathbb Z^2$ splits along the axes. In any other residue write the fractional parts of its coordinates as $\alpha,\beta$. Both belong to $(0,1)$, since both axes are primitive. Subtracting $(\lfloor X\rfloor,0)\in Q$ represents the site whenever $B-Y\ge (B/A)\alpha$. Subtracting $(0,\lfloor Y\rfloor)\in P$ represents it whenever $C-X\ge(C/D)\beta$.

Consequently the numbers of possible hole columns and rows in this residue are bounded by
$$
  m=\lceil(C/D)\beta+\alpha\rceil-1,\qquad
  n=\lceil(B/A)\alpha+\beta\rceil-1 .
$$
Both counts are nonnegative. Let $m',n'$ be their counterparts for the opposite residue $(1-\alpha,1-\beta)$. Adding the ceiling bounds gives $m+m'\le\lceil C/D\rceil$ and $n+n'\le\lceil B/A\rceil$. Thus the total holes in this pair of residues, with repetition if the residue has order two, are at most
$$
 mn+m'n'\le (m+m')(n+n')\le\lceil C/D\rceil\lceil B/A\rceil .
$$
When $A,D\ge2$, this is at most $\Delta$. Indeed
$$
 (C+D-1)(B+A-1)\le AD(BC-AD).
$$
The right side minus the left is increasing in $B,C$ for $B\ge D+1$, $C\ge A+1$. At their minima it is $AD(A+D+1)-(A+D)^2\ge0$, since $AD\ge A+D$. If $A=1$, $D\ge2$, then $C\ge2$, and $B(C-\lceil C/D\rceil)\ge B>D$ proves the same ceiling-product bound. Exchanging the variables covers $D=1$, $A\ge2$.

If $A=D=1$, the ceiling product is $BC=\Delta+1$. The only way the two actual hole counts could reach $BC$ is equality throughout the product bound. Then one residue has $C$ candidate columns and $B$ candidate rows and the other contributes zero, since both cross terms $mn'$ and $m'n$ vanish. All $CB$ rectangle sites in that residue would have to be holes. But its site $(\alpha,\beta)$ belongs to twice the lattice triangle with vertices $(0,0),(1,0),(0,1)$. That triangle lies in both inputs, so this site decomposes. Hence the actual total for the pair is at most $\Delta$ in this case too.

Sum the pair bounds over the $d-1$ nonzero residues and divide by two. This gives $2H\le(d-1)\Delta$ in the crossed case, completing (1). The comparison with the original bound follows from
$$
 (A+C)(B+D)-(\sqrt{AB}+\sqrt{CD})^2=(\sqrt{AD}-\sqrt{BC})^2 .
$$
For instance, in $\Lambda=\mathbb Z^2+\mathbb Z(1/2,1/2)$ the ordered intercepts $(3,4)$ and $(2,1)$ miss $(3/2,7/2)$ on the inner hypotenuse. The triangulation count of the actual sum is $58$ and (1) gives $50$.

A complementary argument for filled lattice triangles allows arbitrary side directions. It proves the conjecture when the feasible lattice translations are collinear or a vertex correspondence has two positive real eigenvalues, and supplies a sufficient test for nonreal eigenvalues. [Fixed points and collinear translations](triangle-fixed-points.md)

## Triangles and quadrilaterals with vertices on corresponding rays

Suppose each filled lattice polygon has an interior lattice site chosen as its origin. After translating the two chosen sites to zero, suppose the cyclic sequences of vertex rays coincide, with primitive generators $u_1,\ldots,u_n$. Let the vertices be $a_i u_i$ and $b_i u_i$ for positive integers $a_i,b_i$. Write $d_i=\det(u_i,u_{i+1})>0$ with counterclockwise cyclic indices, and put
$$
                 F(a)=\sum_i d_i a_i a_{i+1}.
$$
This is the doubled lattice area and hence the triangulation count of the first filled polygon. The triangulation count of the sum is at least $F(a+b)$. Indeed the two inputs decompose into lattice-filled triangles in corresponding angular sectors, and (1) gives precisely the respective summands of $F(a+b)$. The mixed sums of each matched pair stay in their sector. Their two radial sides comprise full primitive lattice intervals from the origin to $(a_i+b_i)u_i$ and $(a_{i+1}+b_{i+1})u_{i+1}$. Triangulations of the local sum sets therefore agree along every seam. Their union is a star-shaped polygonal disk. Extend this triangulation over its convex hull and then insert all other sum sites, subdividing edges as necessary. Its convex hull may in turn be smaller than the global hull; adding the remaining sites outside it also preserves or increases the triangle count. This proves the bound even when the union of the local hulls is nonconvex. The proven local estimates are strict in (1) if $a_i b_{i+1}\ne a_{i+1}b_i$.

* **Three rays.** Every such pair of triangles satisfies the original conjecture, even if their edge directions differ. Rescale the three coordinates by positive factors $c_i$ with $c_i c_{i+1}=d_i$, which have a solution on a three-cycle. In the new variables $x_i=c_i a_i$, $F(a)=x_1x_2+x_2x_3+x_3x_1$. Set $y_i=c_i b_i$. The vector $(\sqrt{2F(a)},x_1,x_2,x_3)$ has Euclidean norm $\sum x_i$, and similarly for $b$. Cauchy–Schwarz yields $2\sqrt{F(a)F(b)}\le (\sum x_i)(\sum y_i)-\sum x_i y_i=F(a+b)-F(a)-F(b)$. For example the rays $(1,0),(0,1),(-1,-1)$ with lengths $(2,3,4)$ and $(7,10,5)$ give strictly nested triangles with no parallel edges between the two.
* **Four rays with an opposite pair.** Cyclically take $u_3=-u_1$. Then $d_1=d_2$ and $d_3=d_4$, and $F(a)=(a_1+a_3)(d_1a_2+d_3a_4)$. For positive numbers $X,Y,X',Y'$ one has $\sqrt{(X+X')(Y+Y')}\ge\sqrt{XY}+\sqrt{X'Y'}$ by Cauchy–Schwarz. This proves the conjecture for these quadrilateral pairs. The two remaining rays can have any inclinations on their respective sides of the common diagonal direction.
* **A boundary center with two sectors.** The same proof works for polygons made from two triangles between three radial directions in an angle of at most $\pi$, sharing a lattice center on the boundary. The area is then $F(a)=a_2(d_1a_1+d_2a_3)$, again a product of positive linear forms.

In each class, equality holds precisely when all successive length ratios $b_i/a_i$ agree, since any unequal adjacent pair supplies a strict excess. Conversely, proportional vertex data give saturated, positively homothetic lattice polygons with compatible fans, for which exact lattice addition and equality follow from the cited theorem. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

The radial area inequality used above can fail on five rays. Take $(1,0),(1,1),(-1,1),(-1,0),(0,-1)$ with lengths $a=(2,2,2,2,2)$ and $b=(1,3,3,1,1)$. Both polygons are strictly convex with interior origin. Direct substitution gives $F(a)=24$, $F(b)=26$, $F(a+b)=98<50+2\sqrt{624}$. The actual sum has $106$ triangles, so the original bound holds. This example distinguishes the radial lower bound from the actual local and global counts. Other strictly nested quadrilaterals and pentagons require sums between different sectors even when every matched sector sum is filled. [Exact obstruction and infinite family](matched-sector-obstruction.md)

Lean 4.33.1 verifies the integer ceiling-product estimate in the strictly ordered case and the algebra that converts a hole bound into (1). The three formal lemmas depend only on propext, Classical.choice and Quot.sound. The geometry, opposite-residue argument and angular gluing remain written proofs. [Lean source](../../proofs/planar-triangulation/CommonRayTriangles.lean) The companion exact enumerator forms actual sumsets and checks the local bounds, the missing-site example and the radial calculations. [Reproducible integer checks](../../checks/planar-triangulation/common_ray_triangles.py)
