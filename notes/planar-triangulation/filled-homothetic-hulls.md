# A filled larger polygon and a sparse homothetic companion

Cole Dexter and GPT 6.2 Astra. Technical note.

Suppose one of two finite noncollinear planar sets is the set of **all** sites of a planar lattice in its convex hull. Suppose the other set has a translate of a positive homothetic copy of that hull as its hull, with scale at most one. Then the Matolcsi–Ruzsa triangulation inequality holds. The polygon can have any number of sides, and the smaller set can have arbitrary missing sites. If both sets are in the same lattice up to translation and the scales differ, equality holds precisely when the smaller set is also filled. There is a second result for a triangular hull with a **negative** homothety of absolute scale at most one. For reflected triangular hulls in a common lattice the proof gives a quantitative strict margin. Both results concern a filled larger summand.

Böröczky and Hoffman already record equality for two filled positively homothetic polygons. Böröczky, Matolcsi, Ruzsa, Santos and Serra prove the equal-hull theorem for arbitrary sets. [Böröczky–Hoffman, p. 76](https://msp.org/involve/2015/8-1/involve-v8-n1-p07-s.pdf) Their three-site theorem and the earlier proof for a parallelogram also cover particular cases. [Original paper, pp. 2–3 and Theorem 7](https://arxiv.org/abs/1812.04117) · [Parallelograms at either scale](homothetic-parallelograms.md)

## Common lattice and counting convention

A filled two-dimensional lattice polygon generates its full lattice by differences, as its filled triangulation is unimodular. The rigidity theorem proves the original inequality if the two input difference groups differ. In the other case translate the sets separately into their common lattice, and align corresponding vertices at zero. The homothety ratio is rational by integrality of corresponding edge vectors. With relatively prime positive scale factors \(k,l\), each remaining vertex pair has the form \(k v_i,l v_i\), or \(k v_i,-l v_i\), with \(v_i\) in the lattice by coprimality. Write \(R=\operatorname{conv}\{v_i\}\), \(A=(kR)_\Lambda\), and \(B\subseteq(lR)_\Lambda\) containing the vertices. For the second theorem the sum of interest is \(A-B\). [Rigidity theorem](shared-difference-rigidity.md)

For a subset containing all vertices of a lattice polygon, let its deficit \(D\) be the triangle count of the filled polygon minus its actual triangle count. By Pick and Euler this is the number of missing boundary sites plus twice the number of missing interior sites. Set \(V=2\operatorname{area}R\) in lattice units. Thus \(\tau(A)=k^2 V\), and \(\tau(B)=l^2V-D_B\).

## An injection on one positive triangle

Let \(R\) first be a triangle and \(k>l\). Given a lattice point \(z\) in \((k+l)R\), write its three nonnegative homogeneous barycentric coordinates \(z_i\) with sum \(k+l\). If \(z_i\ge l\), subtracting the occupied vertex \(l v_i\) leaves a lattice point of \(kR\). Therefore any missing \(z\) has all \(z_i<l\). Such points are strictly interior, since two coordinates less than \(l\) cannot sum to \(k+l\).

Write \(z_i=n_i+\alpha_i\) with \(n_i\) integral and \(0\le\alpha_i<1\). Put \(d=\sum_i\alpha_i\in\{0,1,2\}\), \(p_i=l-1-n_i\ge0\) and \(c=\sum_i p_i=2l-k+d-3\). A nonempty class of candidates has \(c\ge0\). Let \(g=k-l\ge1\),
\[
 T=g+3-2d,\qquad M=l-1-c=g+2-d .
\]
Choose three nonnegative integers \(t_i\) of sum \(T\), each at most \(M\), depending on the residue so that every zero coordinate of \(\alpha\) receives a positive shift. For \(d=0\) take \((g+1,1,1)\). For \(d=1\) at most one coordinate of \(\alpha\) vanishes; put all \(g+1\) units there if it exists and at the first coordinate otherwise. For \(d=2\) every coordinate is positive and \((g-1,0,0)\) suffices. Define a site \(b\) by its coordinates
\[
            b_i=\alpha_i+p_{i+1}+t_i
\]
with cyclic indices. All three coordinates are strictly positive and sum to \(d+c+T=l\). Also \(p_{i+1}+t_i\le l-1-p_i=n_i\). Hence \(z-b=\sum_i(n_i-p_{i+1}-t_i)v_i\) is an integral combination with nonnegative coefficients summing to \(k\). This proves that \(b\) is a lattice site in \(lR\) and that \(z-b\in A\), without assuming that the sides form a lattice basis. If \(z\) was missing, \(b\) is missing from \(B\). The map is injective. From \(b_i\) one recovers the fractional parts, then \(d,t\), all the \(p_i\), and \(z\).

## Any positive polygon

Triangulate \(R\) using only its original hull vertices. On each triangle apply the injection to the filled \(k\)-tile and the restriction of \(B\) to the \(l\)-tile. All three needed vertices are occupied. The output tiles fill \((k+l)R\); every lattice site on each seam is represented because it lies on a tile edge. Every global hole is a hole in the interior of its tile. The assigned missing sites lie strictly inside their respective smaller-input triangles, so the images from different tiles are disjoint. Thus the number \(H\) of global holes is at most the number of missing strict interior sites of \(lR\). In particular the output deficit \(2H\) is at most \(D_B\). Equivalently,
\[
 \tau(A+B)-\tau(A)-\tau(B)\ge 2klV+E_{\rm miss}(B),
\]
where \(E_{\rm miss}(B)\) counts the smaller polygon's omitted boundary sites. If \(B\) contains all interior sites and all vertices, the output is completely filled even when \(B\) omits points along edges.

The difference between the two-filled square-root target \((k+l)^2V\) and the actual squared target is
\[
 D_B\left(1+\frac{2k\sqrt V}{l\sqrt V+\sqrt{l^2V-D_B}}\right)
 \ \ge\ (1+k/l)D_B.
\]
For \(k>l\) this exceeds \(2H\) whenever \(B\) is sparse. If \(D_B=0\) the injection gives zero holes and equality. For \(k=l\) apply the original common-hull theorem directly; its equality characterization likewise forces the two inputs to agree after aligning the hulls. [Original Theorem 2](https://arxiv.org/abs/1812.04117)

## A reflected triangular hull

Take \(R\) triangular and \(k\ge l\). Write the signed barycentric coordinates of a site \(z\in kR-lR\) with sum \(k-l\). In any real split \(z=x-y\) the coordinates of \(x,y\) are nonnegative with respective totals \(k,l\), so \(z_i\le k\) and the sum of the magnitudes of its negative coordinates is at most \(l\).

If at most one coordinate is negative, adding a suitable vertex \(l v_j\) makes all three coordinates nonnegative. This is a lattice representation of \(z\) in \(A-B\). If two coordinates are negative, the remaining one, at index \(j\), is positive; then \(b=k v_j-z\) is a lattice point in \(lR\). It must be absent from \(B\) if \(z\) is missing. Every missing interior \(b\) can receive at most three charges, one from each \(k v_j-b\), each of weight at most two. A missing \(b\) in the relative interior of an edge can receive a charge only when \(j\) is opposite that edge: its other two coordinates must be positive. Then \(z_j=k\) is an exposed boundary and the charge has weight one. Consequently
\[
                 D_{A-B}\le 6I_{\rm miss}(B)+E_{\rm miss}(B)\le3D_B .
\]

The doubled area of \(kR-lR\) is \((k^2+4kl+l^2)V\), as is seen on the standard triangle by listing the six boundary vertices and applying the shoelace formula. In particular a fixed reflected homothety has an extra \(2klV\) beyond the positively homothetic two-filled target. Put \(x=k/l\ge1\), \(s=\sqrt{\tau(B)/(l^2V)}\in(0,1]\). Substituting the deficit estimate gives
\[
 \frac{\tau(A-B)-(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2}{l^2V}
       \ \ge\ 2s^2-2xs+4x-2 \ \ge\ \tfrac32 x.
\]
For \(1\le x\le2\) the quadratic's minimum is \(4x-2-x^2/2\), which exceeds or equals \(3x/2\) on this interval. For \(x\ge2\) its minimum is \(2x\) at \(s=1\). This quantitative strict inequality holds in the common lattice model. For other real placements that do not generate a common difference group, the rigidity theorem supplies the original non-strict sign; the quantitative estimate is not asserted there.

## Reflected polygons with any number of vertices

Let \(R\) have \(s\) vertices. Every site of \(kR-lR\) is a difference of lattice sites when both inputs are filled, for any positive integers \(k,l\). In fact one can choose a vertex as one of the two sites. For such a site \(z\), the polygons \(kR\) and \(z+lR\) meet. We show that their intersection contains a vertex of at least one of them; the corresponding other site is then integral by subtraction.

The equal-scale vertex assertion is Lemma 3.3 of Gardner, Gronchi and Zong (2005). Their Theorem 3.4 gives the filled lattice difference identity at equal scale. The identity at all positive integer scales also follows from published results. For \(k>l\), write \(kR-lR=l(R-R)+(k-l)R\). The normal fan of the first polygon refines the fan of the second, so Theorem 1.1 of Haase, Nill, Paffenholz and Santos splits each lattice site as a sum of sites in these two polygons. Apply Theorem 3.4 to the filled polygon \(lR\) to express the first site as \(u-v\) in \((lR)_\Lambda-(lR)_\Lambda\). Adding the remaining site to \(u\) gives a site of \(kR\). The chord arguments below locate a vertex and control the weight of a hole when the companion is sparse. [Gardner–Gronchi–Zong, pp. 397–398](https://doi.org/10.1007/s00454-005-1169-z) · [Haase–Nill–Paffenholz–Santos, Theorem 1.1](https://arxiv.org/pdf/0711.4393#page=2)

For two translates, take a chord parallel to their translation vector. Since they meet, some chord has length at least the translation length. The chord lengths are piecewise affine in transverse position, with breaks only at projections of vertices. A longest chord can therefore be taken with a vertex at an endpoint. That endpoint or its translate lies in the intersection. Zero translation is immediate.

For unequal sizes take the homothety center as origin and the scale factor in \((0,1)\) from the larger to the smaller polygon. If the center lies in the larger polygon, the smaller polygon is contained in it. Otherwise a ray through the larger meets it in a segment with positive radial endpoints \(a,b\). It meets the intersection exactly when \(a\le\lambda b\). Between successive vertex directions the edges giving \(a,b\) are fixed. The ratio \(b/a\) is a constant times a quotient of two linear functions of the direction. This is monotone or constant on that interval, as one sees by parameterizing directions on a transverse line. At a limiting tangent ray coinciding with an edge, its full interval can only increase the limiting ratio. Thus a maximizing ray passes through a vertex, which must be an endpoint of its chord (on a radial edge take an extreme endpoint). If the entering endpoint is a vertex it belongs to the smaller polygon; if the exiting endpoint is a vertex its scaled copy belongs to the larger one. This proves the claim. Alternatively the equal-scale chord argument already gives complete addition at all bidegrees by the missing-site monotonicity theorem. [Propagation of complete addition](mixed-lattice-holes.md)

For sparse \(B\subseteq(lR)_\Lambda\) containing all vertices, a missed site therefore has the form \(k v-b\) for a hull vertex \(v\) and an omitted \(b\) of \(lR\). For \(k>l\) the charge preserves the interior or boundary weight. Indeed an interior output site gives a strict interior overlap by the interior formula for Minkowski addition, so the maximizing ratio in the proof is strictly larger than \(1/\lambda\). No vertex of the smaller polygon lies in the larger one for an actual hole. A tangent ray maximizing the ratio is impossible: a lone tangent vertex gives ratio one, and along a tangent edge its far vertex would have its scaled copy in the larger polygon. On an interior maximizing vertex ray, a far vertex is excluded by the same last argument. The near vertex then belongs to the strict interior of the smaller polygon, since \(\lambda a<a<\lambda b\). Hence an interior hole can be assigned to an omitted interior \(b\).

For \(k=l\) put \(K=kR\). Zero is represented. Write a nonzero interior hole as \(z=te\), with \(e\) a unit vector and \(t>0\). Since \(te\) is interior to \(K-K\), a longest chord of \(K\) in direction \(e\) has length strictly greater than \(t\). Choose such a chord with a vertex endpoint. If the entry endpoint is a vertex, its translate by \(z\) is in \(K\), representing the hole. A chord contained in a supporting line would be a whole edge, giving this same contradiction. The exit endpoint is therefore a vertex on a line meeting the interior. Moving it back by \(z\) gives an interior lattice site of \(K\) omitted by \(B\).

At all \(k\ge l\), a boundary output site represented by \(kv-b\) must use a boundary site \(b\). Each omitted site receives at most \(s\) charges. This proves \(D_{A-B}\le sD_B\), including equal scales. For a more precise consequence put \(x=k/l\), \(u=\sqrt{\tau(B)/(l^2V)}\), \(n=s-1\), and \(\mu=\operatorname{MV}(R,-R)/\operatorname{area}(R)\), with the mixed-area convention \(\operatorname{area}(R-R)=2\operatorname{area}(R)+2\operatorname{MV}(R,-R)\). The continuous Brunn–Minkowski inequality gives \(\mu\ge1\). The mixed-area formula and the deficit estimate give
\[
\frac{\tau(A-B)-(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2}{l^2V}
    \ge 2x(\mu-u)-n(1-u^2).
\]
The right side attains its minimum on \([0,1]\) at \(u=\min(1,x/n)\). For \(x\ge n\) the minimum is \(2x(\mu-1)\). For \(x\le n\) it is \(2x\mu-n-x^2/n\), which is nonnegative precisely when \(x\ge n/(\mu+\sqrt{\mu^2-1})\) in that interval. Thus the triangulation inequality holds whenever
\[
        \frac{k}{l}\ \ge\ \frac{s-1}{\mu+\sqrt{\mu^2-1}}.
\]
In particular it holds for every \(k\ge l\) on any quadrilateral with \(\mu\ge5/3\). For example, the trapezoid with vertices \((0,0),(5,0),(1,1),(0,1)\) has area \(3\) and difference body of area \(16\), giving \(\mu=5/3\). The triangle argument above gives the stronger quantitative margin for every triangle. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

The barycentric injection and the gluing are written proofs. A standard-library replay computes actual sumsets for sparse lattice companions, checks the injection coordinates, and verifies the distinct positive and reflected bounds. [Exact replay](../../checks/planar-triangulation/filled_homothetic_hulls.py)
