# Ehrhart correction for a saturated planar dilation

Cole Dexter and GPT 6.2 Astra · calculation

Let $P$ be a full-dimensional convex lattice polygon in the plane. Choose coordinates in its ambient lattice so that this lattice is $\mathbb Z^2$. Let $h=2\operatorname{area}(P)>0$, with a lattice fundamental cell of area one, and let $b=|\partial P\cap\mathbb Z^2|$. For each integer $k\ge1$ take $A=kP\cap\mathbb Z^2$, $B=P\cap\mathbb Z^2$, and $g=|A+B|-|A|$. Define
$$F_h(g)=1+\frac{g(g-h)}{2h}.$$
Then
$$
\boxed{|A|=F_h(g)+\frac{h^2-b^2}{8h}.}
$$
For the number $\tau$ of triangles in a straight-line triangulation using all occupied sites, these same sets give
$$
\sqrt{\tau(A+B)}=\sqrt{\tau(A)}+\sqrt{\tau(B)} .
$$
The conjecture's source already records equality for homothetic saturated lattice polygons. The correction above specifies how far the inverse-cardinality expression can differ on those equality examples. [Böröczky et al., introduction](https://arxiv.org/pdf/1812.04117#page=3)

## Integer decomposition

Triangulate $P$ and insert all its lattice sites. An interior site splits its containing triangle into three, and a site inside an edge splits every incident triangle along that edge. The resulting triangles have no other lattice sites in their interiors or on their edges. By Pick's theorem each has area $1/2$. Thus, for a triangle with vertices $v_0,v_1,v_2$, the differences $v_1-v_0,v_2-v_0$ form a basis of the ambient lattice.

Take $z\in (k+1)P\cap\mathbb Z^2$. Pick such a triangle containing $z/(k+1)$. In its difference basis write
$$
z=(k+1)v_0+m_1(v_1-v_0)+m_2(v_2-v_0).
$$
The coefficients are integers by the basis property. Containment gives $m_1,m_2\ge0$ and $m_1+m_2\le k+1$. Consequently $z$ is a sum of $k+1$ triangle vertices, counted with multiplicity. One vertex belongs to $B$ and the sum of the other $k$ belongs to $A$. Convexity gives the reverse inclusion, proving $A+B=(k+1)P\cap\mathbb Z^2$.

## Counts and the correction

A lattice edge with difference $(u,v)$ contributes $\gcd(|u|,|v|)$ boundary points when its ending vertex is excluded. Dilation by $k$ therefore gives $kb$ boundary sites. Pick's theorem applied to $kP$ gives
$$
N(k)=|kP\cap\mathbb Z^2|=1+\frac{hk^2+bk}{2},\qquad
g=N(k+1)-N(k)=hk+\frac{h+b}{2}.
$$
Now $2g-h=2hk+b$, so
$$
F_h(g)=1+\frac{(2hk+b)^2-h^2}{8h}
      =N(k)+\frac{b^2-h^2}{8h}.
$$
If $I$ is the number of interior lattice points of $P$, Pick gives $h-b=2(I-1)$. Thus the correction is positive exactly when $I\ge2$, zero when $I=1$, and negative when $I=0$.

For any noncollinear planar point set with $n$ sites and $b'$ boundary sites, Euler's formula and the edge-incidence count give $\tau=2n-b'-2$. Substitution yields
$$\tau(A)=hk^2,\qquad\tau(B)=h,\qquad\tau(A+B)=h(k+1)^2.$$
Taking square roots gives the asserted equality at every $k\ge1$.

## Determinant five

Use the triangle $P=\operatorname{conv}\{(0,0),(1,0),(2,5)\}$. The two edge vectors at the origin have determinant five. All three edges are primitive, so $h=5,b=3$. Its two interior sites are $(1,1)$ and $(1,2)$. Hence for every $k\ge1$,
$$g=5k+4,\qquad |A|-F_5(g)=\frac25.$$
At $k=1$ the sets $A$ and $B$ each have five sites, their sum has fourteen, and $F_5(9)=23/5$. The triangle counts are $5,5,20$. This refutes the uncorrected bound $|A|\le F_h(g)$ on saturated dilations. More generally, the triangle with third vertex $(2,2m+1)$ has three primitive edges and a correction $h/8-9/(8h)$ with $h=2m+1$. Thus the necessary correction along this family is unbounded as $m$ grows.

## Verification

- [EhrhartCorrection.lean](../../proofs/planar-triangulation/EhrhartCorrection.lean) imports only Lean's standard library. It proves the denominator-cleared correction and first difference given the Ehrhart count, the triangle cross-term identity, and the determinant-five specialization. The geometric triangulation, integer decomposition, Pick argument, and triangle-count interpretation are proved in writing above. Lean 4.33.1 accepts the four declarations with warnings treated as errors. The axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.
- [The exact lattice enumerator](../../checks/planar-triangulation/ehrhart_correction.py) directly enumerates both full lattice sets and all pairwise sums for six polygons and $1\le k\le12$. It checks boundary counts independently of the formulas and verifies equality by integer squaring with a nonnegative cross term. All 72 cases pass.
- To replay the Lean file from the repository root, run `lean -DwarningAsError=true proofs/planar-triangulation/EhrhartCorrection.lean` with Lean 4.33.1.
