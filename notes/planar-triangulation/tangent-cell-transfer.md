# Tangent cells and the limits of separate coset estimates

Cole Dexter and GPT 6.2 Astra. joint research note, 2 December 2026.

Consider a saturated lattice parallelogram $B=Q\cap\Lambda$ and an arbitrary finite planar set $A\subset\Lambda$ with two-dimensional hull $P$. Use the full side vectors of $Q$ as coordinates after translating, so $Q=[0,1]^2$ and $\mathbb Z^2\subset\Lambda$ has finite index $d$. Write $C=A+B$. We obtain exact area representations for $\tau(A)$ and $\tau(C)$ and two lower bounds in each of the $d$ residue classes. A lattice hexagon shows why the separate estimates that prove the homothetic-hull case require a new argument for general $P$. [Homothetic parallelogram theorem](homothetic-parallelograms.md) · [Matolcsi–Ruzsa conjecture, Conjecture 1](https://doi.org/10.1007/s00454-019-00131-9)

## An exact area identity

Let $K=[-1/2,1/2]^2$. At each occupied site $a$ take the set
$$
 a+\bigl(K\cap T_P(a)\bigr),
$$
where $T_P(a)$ is the closed inward tangent cone based at the origin. It is the intersection of $n\cdot x\le0$ over outward supporting normals $n$ at $a$; at an interior site it is the whole plane. A tangent cell can extend outside $P$. Write $U_\gamma$ for the union of the cells in the coset $\gamma\in\Lambda/\mathbb Z^2$, and set $a_\gamma=|U_\gamma|$, where bars on measurable sets denote area. Define $V_\theta,w_\theta$ for $C$ using the tangent cones of $P+Q$. The unit cells in any one coset have disjoint interiors.

An interior site contributes one, and each nonvertex boundary site contributes one half by central symmetry. For a polygon with $v$ vertices, the vertex contributions total $(v-2)/2$. Indeed, fix a direction $e$ parallel to no edge. Its perpendicular coordinate has exactly one maximizing and one minimizing vertex. At all other vertices the line in direction $e$ goes into the interior in exactly one of its two directions; at the two supporting vertices neither direction enters. Thus the sum of the vertex-cone indicators at $e$ and $-e$ is $v-2$. Integrate over $K$ and pair opposite vectors. This vertex calculation applies to every centrally symmetric measurable cell about the origin, with the result scaled by its area. Consequently
$$
 \sum_\gamma a_\gamma=\tau(A)/2,\qquad
 \sum_\theta w_\theta=\tau(C)/2,\qquad \tau(B)/2=d .
$$
The last equality follows from Pick's theorem or directly from the unit square: in each coordinate a fractional class contributes its full interval and an integral class contributes the two endpoint halves. Thus each coset of $B$ has tangent-cell area one.

## Two transfers

First,
$$
 U_\theta+[0,1]^2\ \subseteq\ V_\theta .
$$
For $p\in K\cap T_P(a)$ and $z\in Q$, choose a corner $s$ of $Q$ such that $u=p+z-s$ belongs to $K$, by rounding each coordinate. Every outward normal at $a+s$ on $P+Q$ supports $P$ at $a$ and $Q$ at $s$, so $n\cdot u=n\cdot p+n\cdot(z-s)\le0$. This proves membership in the tangent cell of $a+s$, which stays in the original coset. The planar Brunn–Minkowski inequality for area gives $w_\theta\ge(\sqrt{a_\theta}+1)^2$ for nonempty $U_\theta$.

Second, for every $\gamma,\theta$ pick $b\in B$ in class $\theta-\gamma$. These representatives exist because $Q$ contains a half-open fundamental domain for $\mathbb Z^2$. The same normal argument gives $T_P(a)\subseteq T_{P+Q}(a+b)$, hence $U_\gamma+b\subseteq V_\theta$. With $G=\max_\gamma a_\gamma$, this gives $w_\theta\ge G$. Interchanging the roles of the summands and fixing any $a\in A$ also gives $w_\theta\ge1$, since the corresponding class of $B$ has tangent-cell area one. This establishes the first area bound even when $U_\theta$ is empty. These transfers allow nonprimitive side vectors in $\Lambda$. Saturation supplies all coset representatives; only the four corners are needed for the first inclusion.

In particular, if the input tangent-cell masses are equal in the $d$ classes, summing the first bound gives the full triangulation inequality for this $A,B$. For unequal masses, summing the continuous lower bounds gives $2\sum_\theta\sqrt{a_\theta}$ as the mixed term, and the desired term is $2\sqrt{d\sum_\theta a_\theta}$.

## A physical obstruction to a bound in every class

Take $\Lambda=\mathbb Z^2+\mathbb Z(1/3,1/3)$; both square side vectors are primitive in this lattice. For each integer $h\ge1$, let $R_h=\{0,\ldots,h\}^2$ and $v=(1/3,1/3)$. Set
$$
 A_h=R_h\ \cup\ (-v+R_h)\ \cup\ (v+R_{h-1}).
$$
The hull is the square $[0,h]^2$ plus the segment $[-v,0]$, a hexagon. The summand $B$ comprises the four unit-square corners and the two sites $v,2v$. The corner translates of each class of $A_h$ fill the corresponding class of $A_{h+1}$. Translation by either other site stays inside the indicated class rectangles in $A_{h+1}$, with a diagonal carry when the residue crosses an integer. Thus $A_h+B=A_{h+1}$.

In the zero class of $A_h$, exactly $h^2$ sites lie strictly inside the hull. On its top and right edges there are $2h-2$ nonvertex sites, and the three vertices there have $K$-fractions $1/4,3/8,3/8$. The fractions follow by reflection symmetry of the square and its diagonal. The negative class has the same weights by the central symmetry exchanging these two classes. All $h^2$ sites in the positive class are interior. In residue order $0,v,-v$,
$$
 a=(h(h+1),\ h^2,\ h(h+1)),\qquad
 w=((h+1)(h+2),\ (h+1)^2,\ (h+1)(h+2)).
$$
In the middle class the gain $w-a-1$ is exactly $2h$. For $G=h(h+1)$ it falls strictly short of $\sqrt{G}+a/\sqrt{G}$, since $G(w-a-1)^2-(G+a)^2=-h^2$. This is the stronger pointwise inequality used for integral aligned rectangles. The total gain $\sum(w-a)-3=6h+2$ does satisfy the desired sign, with squared excess $(6h+2)^2-12(3h^2+2h)=4$.

Finally, the two separate lower bounds above do not imply the desired total even when all scalar masses are integers. Take the formal two-class arrays $a=(h^2,(h+1)^2)$, $w=((h+1)^2,(h+2)^2)$. They satisfy both $w_\theta\ge G$ and $w_\theta\ge(\sqrt{a_\theta}+1)^2$, but $\sum(w-a)-2=4h+2$ has square $4$ less than $8\sum a$. This array is only a counterexample to the numerical implication. The physical hexagon and the scalar array delineate two distinct gaps in extending the homothetic proof.

The identities and inclusions have written proofs. The standard-library replay constructs physical sums and computes their tangent coefficients by rational half-plane clipping, independently of the hexagon formulas. From the repository root run `python -B checks/planar-triangulation/check_tangent_cells.py`. [Exact replay](../../checks/planar-triangulation/check_tangent_cells.py)
