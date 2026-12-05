# A smaller filled polygon and the boundary gaps of its homothetic companion

Cole Dexter and GPT 6.2 Astra (Codex). Technical note.

Let \(P\) be a two-dimensional lattice polygon, let \(k,l\) be positive integers, and put \(A=kP\cap\Lambda\). Let \(B\subset lP\cap\Lambda\) contain the vertices of \(lP\). For each edge \(E\) of \(P\), let \(L_E\) be its lattice length and \(g_E\) the greatest gap between consecutive occupied sites of \(B\) on \(lE\), both measured in primitive lattice steps.

**Theorem.** If \(k\ge2\) and each edge satisfies
\[
                         g_E\le\lfloor k/2\rfloor L_E ,
\]
then the output boundary is filled and
\[
          D_{A+B}\le D_B,\qquad
          \sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
\]
Here \(D\) counts missing boundary lattice sites once and missing strict interior sites twice, relative to the set's hull. Equality in the square-root inequality holds precisely when \(B=lP\cap\Lambda\). The interior subset of \(B\) is arbitrary. In particular, a fully occupied lattice boundary suffices at every \(k\ge2\), even if \(l>k\).

Böröczky and Hoffman record equality for two filled positively homothetic polygons. Böröczky, Matolcsi, Ruzsa, Santos and Serra prove the equal-hull inequality for arbitrary inputs and the three-site case with arbitrary companion. The earlier proof handles a filled larger polygon with arbitrary holes in the smaller companion. A separate result treats homothetic parallelograms at either scale. The boundary-gap hypothesis here permits a smaller filled summand. [Böröczky–Hoffman, p. 76](https://msp.org/involve/2015/8-1/involve-v8-n1-p07-s.pdf) · [Böröczky et al., Theorems 2 and 7](https://arxiv.org/abs/1812.04117) · [Filled larger polygons](filled-homothetic-hulls.md) · [Parallelograms](homothetic-parallelograms.md)

## Crossing an occupied edge

Put \(K=kP\). Call \(a\in K\) an anchor if for every primitive outward edge normal \(n\) of \(E\), at each integer height \(n(a)<h\le\max_K n\) the section of \(K\) has primitive length at least \(g_E\) or contains at least \(g_E\) lattice sites.

For an anchor, every lattice site \(z\in(k+l)P\) outside \(a+lP\) is a sum of a site of \(A\) and an occupied boundary site of \(B\). Indeed \(K\) meets \(z-lP\). Follow a segment in \(K\) from \(a\) to a point of their intersection. The first contact with \(z-lP\) is either an integral vertex, giving the required split, or lies in the relative interior of an edge \(z-lE\). In the latter case the inequality of that edge, \(n(x)\ge h=n(z)-l\max_P n\), is violated at \(a\). The section of \(K\) at height \(h\) meets \(z-lE\). If it extends outside the edge, it contains an endpoint. If it lies within the edge, it contains an occupied reflected site: the open spaces between consecutive samples have length at most \(g_E\) and contain at most \(g_E-1\) lattice sites. Either case gives the split.

## A reflected polygon of anchors

Choose a maximum-area triangle with vertices \(p,q,r\) among the vertices of \(P\), and put \(c=p+q+r\). For any \(x\in P\), its three barycentric coordinates in that triangle have absolute values at most one. Each is a signed area ratio obtained by replacing one vertex by \(x\), and convexity of the absolute determinant lets one maximize over vertices of \(P\). Thus \(c-x\) has nonnegative coefficients summing to two, and \(c-P\subset2P\).

Set \(s=\lfloor k/2\rfloor\), choose a vertex \(v\) of \(P\), and write \(c'=sc+(k-2s)v\). Every point \(a_w=c'-w\) for \(w\in sP\) belongs to \(K\). In the outward direction of \(E\), the edge \(c'-sE\) lies at or below \(a_w\) and has primitive length \(sL_E\). The top edge \(kE\) has length \(kL_E\). All sections of \(K\) between these heights have length at least \(sL_E\), by interpolation between the two edge intervals. If the heights agree, the top section suffices. Thus every \(a_w\) is an anchor.

Let \(H=((k+l)P\cap\Lambda)\setminus(A+B)\). For every \(z\in H\) and \(w\in sP\), the crossing argument gives \(z-a_w\in lP\). For lattice \(w\), shifting by \(-a_w\) therefore injects \(H\) into the omitted sites of \(B\). The output edges are filled since a full lattice interval of length \(kL_E\) added to the occupied samples on \(lE\) spans every lattice site of \((k+l)E\). Thus \(D_{A+B}=2|H|\).

Fix an omitted site \(b\) in the relative interior of an edge \(lE\). If it is hit by the injection for \(w\), then \(b+w'-w\in lP\) for every \(w'\in sP\). The supporting inequality for \(lE\) forces \(w\in sE\). Choose a random lattice site \(w\) of \(sP\) as follows.

- If \(sP\) has at least four vertices, give each vertex equal probability. Each edge receives at most one half.
- If \(sP\) is triangular with a lattice site on an open edge, give that site and the opposite vertex mass one half each. Each edge again receives at most one half.
- Otherwise \(sP\) is triangular with three primitive edges. Then \(s=1\) and all \(L_E=1\), so the gap hypothesis leaves no boundary omissions. Any integral anchor works.

Each omitted interior site is hit with probability at most one. Each omitted boundary site is hit with probability at most one half. Summing gives \(2|H|\le D_B\). If \(sP\) contains a strict interior lattice site, choosing it for \(w\) gives the stronger \(|H|\le I_{\rm miss}(B)\).

Set \(V=2\operatorname{area}(P)/\operatorname{covol}(\Lambda)\). Euler's formula and Pick's theorem give \(\tau(A)=k^2V,\ \tau(B)=l^2V-D_B\) and \(\tau(A+B)=(k+l)^2V-D_{A+B}\). Consequently
\[
 \tau(A+B)-(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2
 \ \ge\ 2k\sqrt V\bigl(l\sqrt V-\sqrt{\tau(B)}\bigr).
\]
This is positive for \(D_B>0\), and \(D_B=0\) forces a filled output and equality.

## A certificate at the first dilation

For any \(k\ge1\) the same conclusions hold if for every edge \(E\), **each integer normal height strictly above the minimum on \(kP\)** and at most the maximum contains at least \(g_E\) lattice sites of \(kP\). Every \(a\in K\) is then an anchor. A missing boundary site on \(lE\) can be hit under \(a\) only if \(a\) minimizes the outward normal on \(K\), because all \(b+a-a'\) lie in \(lP\) for \(a'\in K\). For at least four vertices the uniform vertex measure gives any minimizing face mass at most one half. On a triangle each minimizing face is one vertex of mass one third. At the top row the condition gives \(g_E\le kL_E+1\), which still fills the output boundary. The same averaging and deficit calculation apply.

For example, if every edge has an opposite parallel edge, the real-length crossing criterion works whenever \(g_E\le k\min(L_E,L_{-E})\), by interpolation between opposite faces. For a unimodular triangle at \(k=1\) and a fully occupied boundary, the two normal levels give the discrete certificate directly. The unrestricted square-root sign for a filled unimodular triangle at \(k=1\) and arbitrary \(B\) already follows from the source three-site theorem.

There is also a one-sided sufficient condition at every \(k\), including \(k=1\). Fix any lattice \(a\in kP\). For each facet with outward normal \(n\), require \(B\) to contain every lattice \(b\in lP\) for which
\[
               n(b)>l\max_P n-\bigl(k\max_P n-n(a)\bigr).
\]
Facets containing \(a\) in \(kP\) impose no condition. Every lattice \(z\in(k+l)P\) splits as \(x+b\) with \(x\in(kP)_\Lambda,\ b\in(lP)_\Lambda\): triangulate \(P\) into unimodular triangles, write \(z\) as a sum of \(k+l\) corners in its dilated triangle, and allocate \(k\) to \(x\). If \(z\notin a+lP\), some \(n(z)>n(a)+l\max_Pn\) forces \(b\) into the prescribed collar. All output holes thus inject by \(-a\) into input omissions. An omitted boundary \(b\) can only be on a face for which \(a\) is also on the corresponding face of \(kP\); then the putative \(z=a+b\) also has boundary weight one. This proves \(D_{A+B}\le D_B\) and the same square-root conclusion, allowing boundary holes in the output. For a triangle choose \(a\) to be \(k\) times a vertex. Only the strip of homogeneous barycentric height \(<k\) next to the opposite side is prescribed, and the other sites can be chosen arbitrarily subject to retaining the vertices.

There is a limit at \(k=1\) even with a full boundary. Take \(P=\operatorname{conv}((0,0),(1,0),(4,13))\), \(B=\partial(lP)\cap\mathbb Z^2\). Every edge is primitive, so all sites of \(B\) have integer homogeneous barycentric coordinates of total \(l\). Relative to the listed vertices the triples \((4,12,10)/13,(12,10,4)/13,(10,4,12)/13\) represent lattice sites of degree two: their Cartesian coordinates are \((\beta_2+4\beta_3,13\beta_3)\). Their fractional parts sum to two, which is impossible for a point of \(P\) of degree one. After adding any \(l-1\) corners, they therefore remain holes in \(A+B\). For each coordinate choose the triple with entry \(4/13\) there and add only other corners. A translate \(a+lP\) containing all these holes would force each homogeneous coordinate of \(a\), of total one, to be at most \(4/13\). This excludes even a real anchor for the holes in this example. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

For a reverse-size example with both boundary and interior omissions, use the same triangle in the listed counterclockwise vertex order and take \(k=4,l=9\). On each edge of \(9P\) retain both endpoints and the sites at even primitive distance from its first endpoint. Add the strict interior lattice sites \((x,y)\) with \(x+y\equiv3\pmod {47}\). The companion has 15 boundary sites and 11 interior sites. The output has five missing interior sites and the three triangle counts are \(208,35,2187\) for \(A,B,A+B\), respectively.

The standard-library replay checks actual boundary coverage, the facet charging rule, weighted deficits and strictness, and the first-dilation obstruction. [Exact checker](../../checks/planar-triangulation/homothetic_boundary_mesh.py)
