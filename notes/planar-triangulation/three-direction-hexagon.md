# A lattice hexagon summand and an arbitrary planar companion

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

In lattice coordinates take $v_1=(1,0)$, $v_2=(0,1)$, $v_3=(1,1)$ and positive integer lengths $h_1,h_2,h_3$. Let
$$
 Z=[0,h_1]v_1+[0,h_2]v_2+[0,h_3]v_3,\qquad B=Z\cap\mathbb Z^2 .
$$
For **every** finite noncollinear real planar set $A$,
$$
 \sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)} .
$$
Equality holds precisely when, after translation, $A$ consists of all lattice sites of a polygon positively homothetic to $Z$ in the displayed lattice. Both conclusions are invariant under a common invertible affine change of coordinates, allowing separate translations. In lattice terminology these are the centrally symmetric lattice hexagons whose three primitive edge directions have pairwise determinant of absolute value one. Two of the primitive vectors form a basis, and the third then has both coefficients of absolute value one. Changing signs, which translates the segment sums, gives the displayed model.

The square-root inequality for this class was already a direct consequence of the earlier [arbitrary-height row theorem](../arxiv-1812.04117.md#a-sufficient-geometric-condition): every integer hull slice parallel to a generator has both endpoints in the lattice. The argument below gives the simultaneous three-projection estimate (1) and identifies equality. The [integral-slice equality theorem](integral-slice-equality.md) now treats asymmetric polygons and further lattice edge directions. The class allows unbounded areas and point counts and all positive choices of the three edge lengths. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Original conjecture and saturated homothetic equality examples](https://arxiv.org/pdf/1812.04117#page=3)

## Directional growth from a segment

Write $S_i=\{0,\ldots,h_i\}v_i$. Then $B=S_1+S_2+S_3$: for an integer target $(p,q)$ in $Z$, the allowable coefficients of $v_3$ form the nonempty interval $[0,h_3]\cap[p-h_1,p]\cap[q-h_2,q]$ with integral endpoints. In particular, $\tau(B)=2\,\operatorname{area}(Z)=2\sum_{i<j}h_i h_j$, by Pick and the area formula for a planar sum of segments. Areas are ordinary Euclidean areas in the displayed coordinates.

For a finite noncollinear set $D$, let $x_i(D)$ be one less than the number of its occupied lines parallel to $v_i$. Then
$$
 \tau(D+S_i)-\tau(D)\ \ge\ 2h_ix_i(D).
$$
Indeed the hull on each occupied parallel line grows by the full geometric segment. On a nonextreme line the only possible boundary sites are the two endpoints of the hull section. The lower endpoint is occupied after addition exactly when the original lower endpoint was occupied, and likewise at the upper endpoint. Hence each additional occupied point on this line contributes two to the triangle count. On each of the two extreme lines every occupied site is on the boundary and the weight is one. Every occupied line gains at least $h_i$ sites by one-dimensional ordered addition. Adding these lower bounds gives the claim.

For $i\ne j$, projection in the normal direction to $v_i$ sees $h_j+1$ distinct levels of $S_j$. Consequently $x_i(D+S_j)\ge x_i(D)+h_j$. Adding the three segments in any order therefore gives
$$
 \tau(A+B)\ \ge\ \tau(A)+\tau(B)+2\sum_i h_i x_i(A).       \tag{1}
$$

## Converting three projection counts into the mixed term

Write $x_i=x_i(A)$. If the greatest $x_i$ exceeds the other two combined, reduce it to their sum. Otherwise keep it. Denote these three numbers by $w_i$. Set
$$
 r_i=(w_j+w_k-w_i)/2\quad(\{i,j,k\}=\{1,2,3\}),\qquad
 K=\sum_i [0,r_i]v_i .
$$
Every $r_i$ is nonnegative and $K$ has width $w_i$ in the primitive lattice normal to $v_i$. Its area is $\sum_{i<j}r_ir_j$. When $a\le b\le c$ are the three original counts minus one in increasing order, this area equals $ab$ if $c\ge a+b$ and $ab-(a+b-c)^2/4$ otherwise. Permuting and rescaling the three projection functionals gives coordinates $x,y,x+y$ for the discrete projection theorem. The exact extremum proved there implies $\tau(A)/2\le\operatorname{area}(K)$. For odd $a+b-c>0$, the integer triangle bound is slightly stronger. [Sharp three-projection theorem](three-projection-extremum.md)

For any polygons $P,Q$ put $M(P,Q)=\operatorname{area}(P+Q)-\operatorname{area}(P)-\operatorname{area}(Q)$. Adding lattice-direction segments or expanding the area polynomial gives $M(K,Z)=\sum_i h_iw_i$. The mixed-area inequality gives
$$
 \sum_i h_ix_i\ \ge\ M(K,Z)\ \ge\ 2\sqrt{\operatorname{area}(K)\operatorname{area}(Z)}
 \ \ge\ \sqrt{\tau(A)\tau(B)} .
$$
Substitution in (1) proves the sign.

## Equality for a genuine hexagon

Suppose the final inequality is an equality. In (1) every ordering of the three segments must attain its lower bound. In particular $x_i(A+S_j)=x_i(A)+h_j$ whenever $i\ne j$, by putting $j$ first and $i$ second; a strict gain here contributes at least $2h_i$ extra triangles. In each primitive lattice normal coordinate to $v_i$, $S_j$ projects to consecutive integers up to translation and sign. For any finite nonempty real set $X$ and $h\ge1$, equality $|X+\{0,\ldots,h\}|=|X|+h$ forces $X$ to be a translate of consecutive integers. Each occupied coset modulo the integers costs at least $h$ new points, and a gap in a single coset gives strict growth even at the first unit addition.

Thus all three sets of projection levels of $A$ are translates of consecutive integers. Translating in the two coordinate axes puts $A$ in the lattice, and its actual primitive widths are $x_i$. For $P=\operatorname{conv}(A)$, extrusion by the segments gives $M(P,Z)=\sum_i h_ix_i=\sqrt{\tau(A)\tau(B)}$. A lattice triangulation and the mixed-area inequality now give
$$
 \tau(A)/2\ \le\ \operatorname{area}(P)\ \le\
 \frac{M(P,Z)^2}{4\operatorname{area}(Z)}=\tau(A)/2 .
$$
Pick's formula shows that every site of $P$ is occupied, because each missing boundary site would reduce $\tau(A)$ by one and each missing interior site by two. Equality in continuous Brunn–Minkowski makes $P$ positively homothetic to $Z$.

Conversely, after a translation between matching vertices, the homothety ratio is $p/q$ in lowest terms. Integrality of all three nonzero edge lengths of $P$ forces $q$ to divide every $h_i$. Hence the two hulls are $pR,qR$ for a common lattice polygon $R$. A unimodular triangulation of $R$ gives its integer decomposition property. Every lattice site in $(p+q)R$ is an occupied sum, and Pick yields equality. This sufficiency is the homothetic equality family already given in the source paper.

## Prior work and verification

The classical cardinality bound for three projections and the source conjecture's homothetic equality examples are inputs. For the regular one-step hexagon, Fülep and Sieben determined the minimum ordinary site-perimeter for connected polyhexes. The proof here treats the triangle count, arbitrary real companions and independently chosen integer edge lengths. The necessity argument identifies equality for this summand class. The prior-work comparison here concerns the simultaneous three-projection estimate and the characterization of equality. The qualitative sign follows from the earlier row theorem as noted above. The original paper also bounds the maximum of the three projection counts sharply. [Original paper, Remark 16](https://arxiv.org/pdf/1812.04117#page=14)

The proof and equality argument received independent mathematical review. Lean 4.33.1 checks the scalar area formula and the weighted inequality, including the proportionality condition at equality. The projection-count argument and its application to actual sumsets are written proofs. [Lean arithmetic](../../proofs/planar-triangulation/HexagonTransform.lean) The finite replay tests the projection bound, its sharp examples, and the hexagon inequality on actual sums. [Fülep and Sieben, Theorem 5.12](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v17i1r65) · [Primary projection references](three-projection-extremum.md#prior-results-and-verification) · [Exact replay](../../checks/planar-triangulation/three_direction_hexagon.py)
