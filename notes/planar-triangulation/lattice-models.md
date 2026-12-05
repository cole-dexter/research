# Algebraic and integer models for the planar triangulation conjecture

Cole Dexter and GPT 6.2 Astra (Codex). Technical note, November 30, 2026, Pacific time.

Every real counterexample to the planar triangulation conjecture would have a counterpart with real algebraic coordinates and exactly the same three triangulation counts. An integer counterexample also follows under a condition on the shared edge directions. In particular, it follows whenever either summand has rational affine dimension two. The subsequent [two-rank theorem](rank-three-pair.md#real-configurations-reduce-to-integer-configurations) proves that every real counterexample meets this criterion. [Böröczky, Matolcsi, Ruzsa, Santos and Serra, Conjecture 1](https://arxiv.org/abs/1812.04117)

For a noncollinear finite set $X\subset\mathbb R^2$, write $b_X$ for the number of its points on the boundary of its convex hull and $\tau(X)=2|X|-b_X-2$ for its triangulation count. The conjecture asks whether $\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}$.

## Real algebraic coordinates

Fix labeled finite sets $A,B$ and $C=A+B$. For every pair of summand labels, record the label in $C$ of its sum. Record coincidences and distinctions of labels, and record the signs, including zero, of the oriented areas of all triples within each of the three clouds. The resulting diagram is a finite conjunction of polynomial equations and inequalities over the integers.

The real closed field of real algebraic numbers satisfies the same first-order sentences in the ordered-field language as the reals. The existence of this diagram therefore transfers to real algebraic coordinates. The signs preserve full dimensionality and determine every occupied boundary site. Indeed, a site is on the boundary precisely when it lies on a line through a second site with all points on one closed side. The three cardinalities and boundary counts are preserved, giving the claim. At any two prescribed summand cardinalities there are only finitely many candidate labeled sum and orientation diagrams. Quantifier elimination decides each one's realizability, and integer arithmetic tests the strict square-root inequality for its three counts. This decides existence at the prescribed sizes. [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2)

## When a counterexample transfers to integers

For an outer normal $u$, let $X_u$ be the sites of $X$ maximizing $u\cdot x$. Sum over the oriented outer edge normals of the two hulls, taking each positive ray once. An edge with $k$ occupied sites contributes $k-1$ consecutive intervals. Summing these intervals round a polygon gives its number of occupied boundary sites, and a singleton face contributes zero. Since $C_u=A_u+B_u$, this yields
$$
E(A,B):=b_C-b_A-b_B
 =\sum_u\bigl(|A_u+B_u|-|A_u|-|B_u|+1\bigr).
$$
Each term is nonnegative by the one-dimensional sumset inequality. A positive term requires edges of both hulls with the same outer normal.

**Integer reduction.** For each positive term, take the rational vector space generated jointly by the within-face differences $A_u-A_u$ and $B_u-B_u$. Consider the unoriented edge directions for which that space has dimension at least two. If a single invertible real-linear change of coordinates makes all these directions have rational slope (allowing vertical lines), a strict counterexample at $(A,B)$ gives a strict counterexample with integer coordinates and the same summand cardinalities.

To prove this, make the stated change of coordinates and choose a rational basis of the finite-dimensional rational span of all scalar coordinates. Choose rational numbers arbitrarily close to these basis values and extend that assignment rational-linearly to a map $\phi$. Apply $T(x,y)=(\phi(x),\phi(y))$ to all labeled sites of $A,B,C$. This preserves addition. Sufficiently close choices preserve all distinctions among the finitely many sites, so the image of $C$ is exactly the new sumset with the same cardinality.

Every old interior site remains interior under sufficiently small perturbations. For example, a closed disk of positive radius centered there lies inside the old hull. Small displacements perturb the support function of the hull uniformly by at most the largest displacement, so a smaller disk about the displaced site still lies in the new hull. Write $\alpha,\beta,\gamma\ge0$ for the resulting increases in $\tau(A),\tau(B),\tau(C)$. Since cardinalities are fixed, these are exactly the respective decreases in $b_A,b_B,b_C$.

For a positive term of rational dimension one, all differences of both faces are rational multiples of a single vector. Their images remain parallel, and a chosen nonzero difference stays nonzero. For any of the other positive terms, differences on its rational slope satisfy a rational linear equation in the two coordinates, which $T$ preserves. In either case choose the common unit normal of the new parallel faces closest to the old outer normal. It varies continuously for small changes. All original nonface sites had a strict support gap, so the two new exposed faces have precisely their original labels. Their sum labels are preserved as well. Distinct old oriented normals stay distinct for sufficiently small changes. Thus each old positive term contributes its full value, and the new excess $E'$ is at least $E$.

The boundary identity gives $\gamma=\alpha+\beta+E-E'\le\alpha+\beta$. Meanwhile $(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2$ increases by at least $\alpha+\beta$, since its cross term is nondecreasing. The strict failure survives. A common dilation clears denominators.

Two consequences give convenient criteria.

- Three or fewer distinct projective directions always meet the hypothesis. An invertible real-linear change takes any three distinct lines through the origin to the coordinate axes and the diagonal.
- Suppose either summand has rational affine dimension two, meaning that its difference vectors span a two-dimensional space over $\mathbb Q$. Noncollinearity gives two differences which are also real-linearly independent. In their coordinate frame every difference of this summand has rational coordinates, and thus so does the direction of every shared edge.

## Four directions can force an irrational slope

An additive model of order two is an injective relabeling that preserves equalities of pair sums. A model may be translated so the label of zero maps to zero. The following planar set has no noncollinear rational additive model preserving four specified occupied boundary sites.

Put $x=(1,0)$, $u=\sqrt2\,x$, $y=(0,1)$ and $v=\sqrt2\,y$. Form four pairs of generators
$$
(x,u),\qquad (y,v),\qquad (x+y,u+v),\qquad (x+v,u+2y).
$$
Let $A=B$ be the set of sums of these eight generators with coefficients in $\{0,1,2\}$. Each pair consists of parallel vectors, and the four resulting directions are distinct. For a normal perpendicular to one pair $(a,b)$, let $p$ be twice the sum of the other generators on its positive side. Maximizing the normal exposes precisely the sites $p+ia+jb$, $0\le i,j\le2$. Mark the site $p+a+b$ on each of these four edges.

In any additive model, the image of each allowed sum is the same combination of the images of its generators. Indeed, one can append generators singly and use the equality of pair sums between the partial sum plus the next generator and the new partial sum plus zero. This also enforces the displayed relations among generators, including $u+2y$ since $2y$ belongs to $A$.

The image of a marked site is the mean of the images of the four corners with $(i,j)\in\{0,2\}^2$. If the marked image lies on a supporting line, all four corners must lie on that line. Thus each of the four pairs has parallel images. Write $x',y',u',v'$ for the images. Injectivity keeps $x',y'$ nonzero. If they were parallel, the first two constraints would put all generators on one line, contrary to noncollinearity. Hence $u'=a x'$ and $v'=b y'$ for some real $a,b$. The third parallelism, expressed in the basis $(x',y')$, gives $a=b$. The fourth gives $ab=2$. Rational images would make $a,b$ rational, which is impossible.

The original pair $A=B$ satisfies the conjecture by its equal-hull case. The example shows why preserving all additive incidences and selected boundary labels can force irrationality. The subsequent [two-rank theorem](rank-three-pair.md#real-configurations-reduce-to-integer-configurations) guarantees an integer counterpart to every hypothetical strict failure. The new pair retains the failure and the two summand cardinalities. [Böröczky et al., Theorem 2](https://arxiv.org/pdf/1812.04117#page=3)

## Saturated polygons and missing sums

Let $A=P\cap\Lambda$ and $B=Q\cap\Lambda$ for two lattice polygons in one full-rank lattice $\Lambda$. Normalize area by its covolume. Every boundary lattice site of $P+Q$ is an actual sum. On each exposed edge, the summands' faces give consecutive lattice sites in the common primitive direction, with a vertex contributing a singleton. Adding the two intervals of integers fills the resulting boundary edge. If $H$ is the number of interior lattice sites of $P+Q$ absent from $A+B$, Pick's theorem gives $\tau(A+B)=2\operatorname{area}(P+Q)-2H$. The conjecture for this pair is therefore equivalent to
$$
H\le \operatorname{area}(P+Q)-\operatorname{area}(P)-\operatorname{area}(Q)
       -2\sqrt{\operatorname{area}(P)\operatorname{area}(Q)}.
$$
Gardner and Gronchi's Theorem 7.2 estimates the number of lattice sites of the entire geometric sum $P+Q$. An estimate on $H$ also requires information about their representation as sums of sites. [Gardner and Gronchi, *A Brunn–Minkowski inequality for the integer lattice*](https://doi.org/10.1090/S0002-9947-01-02763-5)

If the summands are saturated in two individual lattices, the reduction above preserves both individual saturations. Include each lattice basis in the finite approximation data. On each lattice $T$ agrees with the real-linear map specified by the two basis images. For sufficiently close choices each such map is invertible, preserving saturation in its image lattice. Those two image lattices can still differ, even after clearing denominators. For example, $\mathbb Z^2$ and $M\mathbb Z\times\mathbb Z$ retain index $M$ under any such map, since both restrictions agree with the real-linear map on $\mathbb Z^2$.
