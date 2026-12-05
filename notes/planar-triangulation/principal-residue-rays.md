# Normalized triangle counts for all powers of sparse lattice seeds

Cole Dexter and GPT 6.2 Astra. Technical note.

Let $A$ be a finite noncollinear lattice set, $P=\operatorname{conv} A$, and $hA$ the sumset of $h$ copies of $A$. Write $\tau(X)=2|X|-|X\cap\partial\operatorname{conv}X|-2$. The rings below remember the actual occupied sites. They can differ from the Ehrhart rings that instead use all lattice sites in every dilate.

**Polygon theorem.** Suppose the complex homogeneous semigroup ring $R=\mathbb C[\mathbb N\{(a,1):a\in A\}]$ is Cohen–Macaulay, and so is the analogous ring $R_e$ of $A\cap e$ for every edge $e$ of $P$. Then $\tau(hA)/h^2$ is nondecreasing for every positive integer $h$. In particular
$$
\sqrt{\tau((k+l)A)}\ \ge\ \sqrt{\tau(kA)}+\sqrt{\tau(lA)}
\qquad(k,l\ge1).
$$
If $\tau(2A)>4\tau(A)$ then every step and the displayed inequality are strict. The section on triangular hulls below gives a purely combinatorial hypothesis and proof, with arbitrary spacing of occupied edge sites. The result addresses two powers of one seed. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Earlier all-power families](ray-monotonicity.md) · [Original equal-hull theorem](https://arxiv.org/abs/1812.04117).

## The boundary and the interior Hilbert functions

Translate $A$ into the lattice and take $0A=\{0\}$. The monomial basis of $R$ in degree $h$ is indexed by $hA$. Let $I$ be the monomial ideal indexed in positive degrees by the points strictly inside $hP$. Adding any point of $sP$ to an interior point of $hP$ stays in the interior of $(h+s)P$, so this does define an ideal. It is nonzero: the sum of three noncollinear seed sites, spanning a triangle with interior barycenter, is strictly inside $3P$. Put $B=R/I$. Denote an ordinary graded Hilbert series by $\operatorname{Hilb}$.

The ring $B$ is Cohen–Macaulay of dimension two. To see this, work over the polynomial presentation of $R$, with one variable for every seed site. Restriction to edge monomials is a ring map, because the edge is exposed. Take the signed difference of the endpoint restrictions from two consecutive edges at each vertex. With consistent cyclic orientations one obtains the exact sequence
$$
0\longrightarrow B\longrightarrow
 \bigoplus_{e}R_e\longrightarrow
 \bigoplus_{v}\mathbb C[X_v]\longrightarrow\mathbb C\longrightarrow0.
$$
In positive degrees, the two distinct endpoint monomials of an edge allow independent endpoint coefficients. The matched tuples glue uniquely to coefficients at the occupied boundary sites. In degree zero the map between the direct sums is the incidence map of a cycle, with constant kernel and one-dimensional cokernel. The depth lemma gives depth at least one for the kernel of the last surjection, then depth at least two for $B$, and hence depth at least three for $I$ from $0\to I\to R\to B\to0$. The hypotheses supply depths two for each $R_e$ and three for $R$. Thus $R$ and $I$ are Cohen–Macaulay of dimension three. [Depth lemma](https://stacks.math.columbia.edu/tag/00LX).

Set
$$
\sum_{j\ge0}H_jz^j=(1-z)^3\bigl(\operatorname{Hilb}R+\operatorname{Hilb}I\bigr).
$$
All $H_j$ are nonnegative integers: for each Cohen–Macaulay module its numerator counts the graded dimensions after quotient by a regular sequence of three generic linear forms. In positive degrees the coefficients of the two Hilbert series sum to $\tau(hA)+2$; their degree-zero sum is one. Consequently $H_0=1$, $H_1=\tau(A)-1$ and $H_2-H_1=\tau(2A)-4\tau(A)\ge0$. The last inequality is the published equal-hull theorem (or subdivide a doubled triangulation into four triangles per original triangle). [Böröczky, Matolcsi, Ruzsa, Santos and Serra, Theorem 2](https://arxiv.org/abs/1812.04117).

We claim $H_3\ge1$. Write $p(z)=(1-z)^3\operatorname{Hilb}R$ and $p_e(z)=(1-z)^2\operatorname{Hilb}R_e$. These are Hilbert functions of standard graded Artinian quotients. If $\deg p\ge3$, then $[z^3]p\ge1$, since a standard graded algebra with degree three zero has no higher nonzero degree. This proves the claim in this case. Otherwise $\deg p\le2$, and every $\deg p_e\le2$. Here are the details of that degree comparison. For a Cohen–Macaulay standard graded algebra its absolute polynomial-ring regularity is the degree of its Hilbert numerator: quotient by generic regular linear forms preserves regularity and gives an Artinian quotient whose regularity is its last nonzero degree. The defining Koszul complex computes the graded Betti numbers over the polynomial ring on all seed variables. Give its monomials and exterior generators the nonnegative integral weight specified by the slack in a supporting functional of $e$, homogenized in degree. The complex splits by weight; its weight-zero subcomplex is exactly the Koszul complex of $R_e$ over its own site variables. Thus each edge Betti degree occurs in the full resolution in the same homological position. This proves $\deg p_e=\operatorname{reg} R_e\le\operatorname{reg} R=\deg p$.

If there are $d$ edges, the exact sequence above gives
$$
 b(z)=(1-z)^2\operatorname{Hilb}B
      =\sum_e p_e(z)-d(1-z)+(1-z)^2.
$$
Now $b_2=1+\sum_e[z^2]p_e\ge1$ and $b_3=0$. Since $\sum H_jz^j=2p(z)-(1-z)b(z)$, this gives $H_3\ge1$ also when $\deg p\le2$.

In the coefficient formula obtained by dividing $\sum H_jz^j$ by $(1-z)^3$, combine $H_0=1$ with one unit from $H_3$ and the Euler constant $-2$. At every $h\ge1$ the result is
$$
\frac{2\tau(hA)}{h^2}=
 2+H_1+H_2+\frac{H_1-H_2}{h}
 +(H_3-1)K_3(h)+\sum_{j\ge4}H_jK_j(h),
$$
where $K_j(h)=0$ for $h<j$, and otherwise
$K_j(h)=(1-(j-2)/h)(1-(j-1)/h)$. The cancellation holds also at $h=1,2$ since $(h-1)(h-2)=0$ there. Each $K_j$ is nondecreasing for $j\ge3$; the $1/h$ term is nondecreasing by doubling, strictly so when doubling is strict. Multiplying the normalized square-root inequalities at $k,l$ by their respective degrees gives the all-pairs assertion.

**A nonsaturated pentagon.** Let $P$ have vertices $(0,0),(3,0),(3,1),(1,3),(0,2)$. To all its sites in $\mathbb Z^2$ add the two sites $(1/5,0),(1/7,2/7)$. The base ring of the filled polygon is standard graded by unimodular triangulation and Cohen–Macaulay by Hochster's theorem for normal affine semigroup rings. The enlarged ring is free over that ring with the 35 monomials of remainders $0\le i<5$, $0\le j<7$: reducing five or seven copies uses sites already in the polygon and distinct remainders have distinct spatial classes modulo $\mathbb Z^2$. Thus a regular parameter sequence remains regular, and the extension has the same dimension. The same argument applies to the bottom edge using the five remainders; all other edge rings are those of complete lattice intervals. This gives a pentagonal example with an unequally spaced occupied edge. For example $(1/5,1)$ is in the pentagon and in the new difference lattice, but is absent from the seed. [Hochster, Rings of invariants of tori, Cohen–Macaulay rings generated by monomials, and polytopes](https://doi.org/10.2307/1970791).

## Triangular hulls: a direct counting proof

Let $A$ be a finite set in a translate of a planar lattice. Suppose its convex hull is a triangle with vertices $v_0,v_1,v_2$. Let $hA$ mean the sumset of $h$ copies of $A$. For noncollinear $X$ write $\tau(X)=2|X|-|X\cap\partial\operatorname{conv}X|-2$.

Write $\widehat v=(v,1)$ and $S=\mathbb N\{\widehat a:a\in A\}$, including zero. Let $S_0=\mathbb N\{\widehat v_0,\widehat v_1,\widehat v_2\}$. A residue is a coset of $\mathbb Z S_0$ in $\mathbb Z S$, a finite group. Assume each residue $\gamma$ has an element $w_\gamma\in S$ such that
$$
S\cap\gamma=w_\gamma+S_0. \tag{1}
$$
The occupied boundary sites need not be equally spaced, and interior sites may be omitted.

**Triangular theorem.** Under (1), $\tau(hA)/h^2$ is nondecreasing at every positive integer $h$. In particular, for all $k,l\ge1$,
$$
\sqrt{\tau((k+l)A)}\ \ge\ \sqrt{\tau(kA)}+\sqrt{\tau(lA)}.
$$
If the original doubling inequality is strict then every monotonicity step and the displayed inequality are strict. The unrestricted conjecture also allows two unrelated summands.

**Proof.** The three homogenized vertices are linearly independent. Each $w_\gamma$ is a nonnegative linear combination of them, with coefficient sum an integer $d_\gamma$, its degree. The zero residue consists exactly of $S_0$. At degree $h$ it gives the triangular mesh on the vertices, with $\binom{h+2}{2}$ sites and $3h$ boundary sites. Assigning the constant $-2$ in Euler's formula to this class gives a normalized contribution of one.

For a nonzero residue, $w_\gamma$ has at most one zero barycentric coefficient. Otherwise it would be an integer multiple of a single homogenized vertex and in the zero residue. Put $\epsilon_\gamma=1$ when one coefficient is zero, and put it equal to zero otherwise. At $h\ge d=d_\gamma$ the residue contains exactly $\binom{h-d+2}{2}$ sites. Its boundary consists of the $h-d+1$ sites obtained without using the vertex opposite the zero coordinate, if there is such a coordinate. Its normalized contribution is
$$
f_{d,\epsilon}(h)=\frac{(h-d+1)(h-d+2-\epsilon)}{h^2},
\qquad f_{d,\epsilon}(h)=0\text{ for }h<d. \tag{2}
$$
Every nonzero residue has positive degree. For $d\ge2$ both factors $1-(d-1)/h$ and $1-(d-2+\epsilon)/h$ are nonnegative and nondecreasing on the support. The $d=1,\epsilon=1$ contributions are constant. The $I$ terms with $d=1,\epsilon=0$ are $1+1/h$ each, with negative increment $-1/[h(h+1)]$. These correspond to the $I$ occupied interior sites of $A$.

Write $U,V$ for the numbers of degree-two generators with $\epsilon=0,1$, respectively. After multiplying by $h(h+1)$, the increment of a degree-two interior term is one, and that of a boundary term is $2-1/h-1/(h+1)\ge1/2$. These formulas include $h=1$. The original equal-hull theorem applied to $A,A$ gives $\tau(2A)\ge4\tau(A)$; directly one can subdivide each input triangle into four at the edge midpoints after doubling. At the first step (2) expresses exactly this inequality as $I\le U+V/2$, since degrees above two have no contribution. Thus the degree-two increments cover all losses at every step. Strictness at the first step persists. Finally multiply normalized square-root monotonicity at $k$ and $l$ by $k$ and $l$, respectively, and add. [Böröczky, Matolcsi, Ruzsa, Santos and Serra, Theorem 2](https://arxiv.org/abs/1812.04117).

**Algebraic interpretation.** Condition (1) is equivalent to the simplicial affine semigroup algebra $\mathbb C[S]$ being Cohen–Macaulay. Over the corner polynomial ring $\mathbb C[S_0]$ the algebra is finite: a positive multiple of every generator is a nonnegative integer combination of the corners. The corner variables form a homogeneous system of parameters. Every residue occurs because a submonoid of a finite group is a subgroup. Under (1) the residue summands are free rank-one modules over the corner ring, giving Cohen–Macaulayness. Conversely in a Cohen–Macaulay ring the three parameters form a regular sequence. Choose monomials lifting a homogeneous basis of the quotient by these variables. They generate the ring over the corner ring by induction on degree. Successive application of the regular-sequence Hilbert-series identity shows that the sum of the shifted free-module Hilbert series equals the ring's Hilbert series. The resulting surjection from that sum is injective in every degree. Two generators in the same residue would have intersecting corner translates: their difference is an integer combination of the corners. Hence there is exactly one in each residue, proving (1). [Regular-sequence characterization](https://stacks.math.columbia.edu/tag/02JN).

**Examples with a nonuniform occupied edge.** Take $v_0=0,v_1=(1,0),v_2=(0,1)$, together with $(1/5,0)$ and $(1/7,2/7)$. Reduce the last two multiplicities modulo five and seven. A block of five of the first point is replaced by one $v_1$ and four zeros; a block of seven of the second is replaced by one $v_1$, two $v_2$ and four zeros. Distinct remainders lie in distinct corner residues, by projection to each prime denominator. This proves (1). Further interior sites of distinct new prime denominators, with numerators nonzero modulo their respective primes, give the same conclusion and allow arbitrarily many interior sites. The triangular hull, its nonuniform bottom edge, and arbitrarily many interior sites distinguish the examples from the earlier parallelogram tilings, line-and-apex seeds and at-most-four-site seeds. Collisions among formal multiset sums occur at finite degrees.

**A limit of the argument.** Take all nine boundary lattice points of the triangle with vertices $(0,0),(3,0),(0,3)$. In homogeneous integer coordinates that sum to $3h$, the residue $(1,1,1)\bmod 3$ is absent at degree one and has the three minimal elements given by the permutations of $(4,1,1)$ at degree two. For example $(4,1,1)=(2,1,0)+(2,0,1)$. Every later point in this residue is one of those plus corner multiples. Its normalized weight is $2\binom{h+1}{2}/h^2=1+1/h$ for $h\ge2$. Thus a residue newly occupied in degree two can decrease at subsequent steps when it has multiple minimal generators. Here the whole sum fills its triangle for every $h\ge2$: at degree two, subtract a corner when a coordinate is at least three; if the remaining site is the missing center, the displayed splits apply. The only remaining site is $(2,2,2)=(2,1,0)+(0,1,2)$. In higher degrees subtract a corner inductively. The total normalized count stays at nine from degree two.

The five-point seed $\{(0,0),(1,0),(2,7),(1,1),(1,3)\}$ has primitive edges but a negative ordinary Hilbert numerator coefficient. Its counts for $h=0,\ldots,5$ are $1,5,15,33,59,92$, giving $[z^5](1-z)^3\sum|hA|z^h=-1$. Neither example gives a counterexample to the original conjecture.

**Mixed-surplus check.** Even with a common full difference lattice the sparse analogue of normalized mixed-cell surplus monotonicity is false. Let $A=\{0,e_1,e_2\}$ and $B=2A\setminus\{(1,1)\}$. Directly $A+B=3A$, hence $kA+B=(k+2)A$ for every $k\ge1$. With $\tau(B)=3$, the normalized surplus $(\tau(kA+B)-\tau(kA)-\tau(B))/k=4+1/k$ is strictly decreasing. This does not transfer the separate monotonicity proved for filled input polygons to their sparse counterparts.

The [standard-library replay](../../checks/planar-triangulation/principal_residue_rays.py) enumerates actual powers, the principal residues on a nonuniform edge, both countermodels to intermediate implications, and the pentagon's Hilbert numerator. From the repository root run:

~~~sh
python3 -I checks/planar-triangulation/principal_residue_rays.py
~~~
