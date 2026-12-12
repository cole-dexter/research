# Maximum volume with a separate area interval for each face

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this research note and the accompanying code.

This is a proposed mathematical solution to [Frida Mauer's MathOverflow question 149104](https://mathoverflow.net/questions/149104). We interpret a polyhedron as a bounded three-dimensional polyhedral solid with nonempty interior, equal to the closure of its interior, with planar polygonal boundary faces. This excludes self-intersecting surfaces counted with multiplicity.

## Results

Let $0<p_i\le q_i$ be rational, with $1\le i\le n$. Require exactly $n$ labelled faces of areas $a_i\in[p_i,q_i]$.

* Feasibility is equivalent to $n\ge4$ and $p_i<\sum_{j\ne i}q_j$ for every $i$.
* Whenever feasible, the maximum volume $V$ is attained. **Every maximizer is convex.** All but at most one face have area equal to their upper bound.
* The maximum is a positive real algebraic number. Its degree over the rationals is at most $4^{10n-10}$, independently of the sizes of the bounds.
* An algorithm detects infeasible data and otherwise decides $r\le V\le s$ for rational $r,s$. It can also construct a maximizing polytope with real algebraic coordinates.

The degree bound gives a proper subclass for each fixed number of faces. Whether the union of possible values over all $n$ omits some positive algebraic numbers is a separate question.

## From a solid to a convex body

We use [Abrosimov, Makai, Mednykh, Nikonorov and Rote](https://arxiv.org/abs/1304.6579), especially p. 3 on Brunn's theorem, Theorem 1, Theorems F′ and G′, and Proposition 7. Coincident normals require care because simply adding the corresponding areas can change the face count.

Write $u_i$ for the outer unit normals. The divergence theorem gives $\sum_i a_i u_i=0$. The normals span space. Otherwise a nonzero vector $w$ orthogonal to them would give zero flux for the field $(w\cdot x)w$, whose divergence is strictly positive. Thus $n\ge4$ and $a_i<\sum_{j\ne i}a_j$, since equality would make all normals collinear. Conversely, if the feasibility test holds, take $a_i=q_i$ unless one $q_i$ is at least the sum of the others. In that case lower just that entry to a rational value strictly between $\max(p_i,\max_{j\ne i}q_j)$ and $\sum_{j\ne i}q_j$. The resulting areas satisfy the strict polygon inequalities. Theorem 1 of the cited paper realizes them by a convex polytope with exactly $n$ faces.

Relax the problem to labelled areas and normals satisfying the bounds, balance and spanning, allowing repeated normals. Minkowski's theorem realizes $\mu=\sum_i a_i\delta_{u_i}$ as the surface area measure of a unique convex polytope $K$ up to translation. Equal normals contribute to one facet. Center $K$ at its volume centroid and write $h_K(u)=\max_{x\in K}u\cdot x$.

For any solid $P$ with those data, the [Wulff inequality and its equality case](https://arxiv.org/abs/1503.06705), applied to the positive surface tension $h_K$, give

$$
3|K|^{1/3}|P|^{2/3}\le \sum_i a_i h_K(u_i)=3|K|.
$$

The last identity follows by the divergence theorem on $K$. Equality requires a translate and dilate of $K$ up to a null set. Equal volumes force unit dilation, and regular closed solids equal almost everywhere are equal as closed sets. Thus a nonconvex $P$ loses strictly in this comparison.

The relaxed maximum is attained. Surface area is bounded by $\sum_i q_i$, so the isoperimetric inequality bounds volume above. Take a maximizing sequence with volume bounded away from zero. Its diameter is bounded by $3\pi\,\mathrm{diam}(K)|K|<|\partial K|^2$ (Proposition 7 above, with surface area on the right). Pass to subsequences of the centred bodies in the Hausdorff metric by Blaschke selection, and of the labelled data by compactness. The limit has positive volume, and continuity of surface area measures identifies its measure with the sum of the limiting atoms. Hence the limiting normals span and the limit belongs to the relaxed class.

## First variation along balanced paths

For a smooth family write $h_i$ for the supporting heights and $c_i$ for the area centroids of its facets. Here each index refers to one distinct facet, with any coincident labels already combined. On a smooth interval with fixed incidence data,

$$
3V=\sum_i a_i h_i,\qquad
V'=\sum_i a_i(h_i'-c_i\cdot u_i'),\qquad
2V'=\sum_i(h_i a_i'+a_i c_i\cdot u_i'). \tag{1}
$$

For the middle formula differentiate $u_i\cdot x=h_i$ on a moving face. Its normal velocity at $x$ is $h_i'-u_i'\cdot x$. Integrating gives the displayed formula, also proved algebraically below by triangulation. Differentiating the first equality and subtracting the second proves the last.

Here is why this computation suffices even when the original polytope has nonsimple vertices. On a small interval $0<t<\epsilon$ with distinct moving directions, the centred realization is semialgebraic for semialgebraic data. Indeed a vertex is the intersection of three independent supporting planes. Listing which such intersections satisfy the half-space inequalities, identifying duplicates and choosing cyclic orders on faces gives finitely many descriptions by polynomial conditions. Areas, volume and the volume centroid follow by triangulating the polygons and coning to an interior point. Conversely these conditions specify the unique centred realization by Minkowski uniqueness. Real quantifier elimination gives a semialgebraic graph. One-variable semialgebraic functions are piecewise smooth and semialgebraic subsets of a line are finite unions of points and intervals. Shrinking $\epsilon$ gives fixed incidence data and smooth vertex functions on this open interval.

Theorem G′ gives continuity at zero up to translation, and centering at the volume centroid fixes the translation continuously. If the limiting normals are distinct, the individual facets and their centroids converge too. Every subsequential limit of a facet lies in the corresponding limiting facet and has its full area by continuity of planar area in converging planes. A proper compact convex subset of a polygon with interior cannot have its full area. Thus for smooth input data with distinct limiting normals, the right side of the last identity in (1) has its expected limit. The mean value theorem gives the one-sided derivative of volume at zero. When two normals coalesce at zero we will use (1) on the open interval.

## A repeated direction cannot maximize volume

Suppose a direction $u$ has several labels in a relaxed maximizer. Split its labels into two nonempty groups of total areas $a,b$. Choose a unit vector $v\perp u$. Move the two groups to the unit normalizations of

$$
u+t v/a,\qquad u-t v/b.
$$

The first-order change in balance cancels. Restore exact balance by moving two other nonparallel directions, keeping their respective groups together. Such directions exist by spanning. The differential of the sum of their weighted unit normals is onto, since the two tangent planes span space. In normalized tangent coordinates select three independent scalar variables and apply the implicit function theorem. The corrections are analytic and $O(t^2)$, with derivatives $O(t)$. They are semialgebraic since the local solution is unique in a small box and all the equations there are semialgebraic. Spanning persists and all labelled areas remain fixed.

For small $t>0$ the two new facets are separated in the $v$ direction. Write $H_+,H_-$ for support values at the two **unnormalized** vectors. Subtracting the supporting inequalities shows that on the plus facet $v\cdot x\ge d_t$, and on the minus facet $v\cdot x\le d_t$, where

$$
d_t=\frac{H_+-H_-}{t(1/a+1/b)} .
$$

The distance between their centroid coordinates stays bounded below by a positive constant. Indeed, let $D$ bound the diameters by continuity. On either facet the tangential gradient of $v\cdot x$ has length at least $1/2$ for small $t$. Each one-sided strip of coordinate width $\delta$ along the separating plane therefore has area at most $2D\delta$. Take $\delta=\min(a,b)/(4D)$. At least half of each facet is at coordinate distance at least $\delta$ on its own side, so $(c_+-c_-)\cdot v\ge\delta$.

Since the centred bodies stay bounded, (1) now yields

$$
2V'(t)=(c_+-c_-)\cdot v+O(t)>0
$$

throughout a small positive interval. Continuity at zero gives a strict volume increase, contradicting maximality.

Thus the relaxed maximum has precisely $n$ distinct facets and solves the original problem. The strict Wulff comparison proves convexity of every maximizing solid.

## Which area bounds can be slack?

At a maximizer first vary just the directions. On the product of tangent planes the balance differential $L((w_i))=\sum_i a_i w_i$ is onto. Every vector in its kernel is the velocity of a two-sided balanced semialgebraic path by the same implicit function argument. Formula (1) shows that $\sum_i a_i c_i\cdot w_i$ vanishes on this kernel. This functional factors through $L$, so there is a vector $x$ such that

$$
c_i=x+r_i u_i,\qquad r_i=h_i-x\cdot u_i.
$$

Indeed $c_i-x$ is orthogonal to every tangent vector at $u_i$. Now change one area, again adjusting normals to maintain balance. Differentiating balance and using $u_i\cdot u_i'=0$ in (1) gives

$$
2V'=\sum_i r_i a_i'.
$$

If $a_i<q_i$, an increase is feasible, so $r_i\le0$. If $p_i<a_i<q_i$, both changes are feasible and $r_i=0$. For $i\ne j$, the centroid of facet $i$ lies in its relative interior. Thus $r_i(u_i\cdot u_j)<r_j$. If $r_i\le0$, then $r_i\le r_i(u_i\cdot u_j)<r_j$. Two nonpositive offsets would give incompatible strict inequalities. This proves the assertion about the upper bounds.

## Algebraicity and exact comparison

For a fixed number of facets a convex polytope has at most $2n-4$ vertices by Euler's formula and the vertex degree bound. Describe the allowed polytopes by unit normals, support heights, and vertices as in the semialgebraic description above. Require no nonzero recession direction, an interior point, distinct directions and a positive area polygon on every plane. For example the cyclic order can be enforced by requiring each oriented polygon edge to have all other vertices of that facet strictly on the inner side in its plane. Triangulation gives polynomial area and volume formulas. All coefficients are rational. This gives an effective first-order formula $F(v)$ over the reals for achievable convex volumes.

The formula $F(v)\land\neg\exists w\,(F(w)\land w>v)$ defines a singleton whenever the data are feasible. By real quantifier elimination its element is algebraic. Adding $r\le v\le s$ and testing for existence decides the comparison, including equality. Real algebraic sample points for the maximizing witnesses give a construction.

## An explicit degree bound

Translate the common point $x$ to zero. Now $c_i=h_i u_i$. Fix the actual oriented face triangulation of a maximizer. Each area is a rational endpoint except possibly one free area, in which case impose the equation $h_i=0$ for that face. This suffices to bound the degree of a single maximum. No search over the choices needs to be included in that bound.

Use complex coordinates, extending the dot product **bilinearly**. For every oriented triangle $T=(p,q,r)$ set $D_T=(q-p)\times(r-p)/2$. Impose $u_i\cdot u_i=1$, the incidences $u_i\cdot p=h_i$ for each vertex on facet $i$, and

$$
\sum_{T\subset i} D_T=a_i u_i,\qquad
\sum_{T\subset i}(p+q+r)(D_T\cdot u_i)=3a_i h_i u_i,\qquad
3V=\sum_i a_i h_i .
$$

These are the oriented area, centroid and volume equations, all satisfied by the chosen maximizer. There are at most $3(2n-4)+4n+1+1=10n-10$ scalar variables for vertices, normals, heights, the possible free area and volume. All equations have degree at most four.

On each irreducible component take differentials in its function field over $\mathbb C$. Incidence and the unit equations give $D_T=(D_T\cdot u_i)u_i$, including for degenerate triangles. In particular $p\cdot D_T=\det(p,q,r)/2$, so $V=\sum_T\det(p,q,r)/6$. The closed oriented triangulation gives

$$
dV=\frac13\sum_T D_T\cdot(dp+dq+dr).
$$

Indeed expansion differs from differentiating the determinant sum by oriented edge terms $(p\times q)\cdot(dp+dq)/6$, which cancel in opposite pairs. Substituting $u_i\cdot dp=dh_i-p\cdot du_i$ and the area and centroid equations yields

$$
dV=\sum_i(a_i\,dh_i-a_i h_i u_i\cdot du_i)=\sum_i a_i\,dh_i.
$$

On the other hand $3dV=\sum_i a_i\,dh_i$, because $h_i\,da_i=0$ for every face. Thus $dV=0$. In a finitely generated field over $\mathbb C$ this makes $V$ constant in characteristic zero, as seen by extending any transcendental element to a separating transcendence basis.

The affine Bézout bound gives at most $4^{10n-10}$ irreducible components. To see the bound, start in affine $N$-space and successively impose each equation. Track the sum of $\deg X\cdot4^{\dim X}$ over current components. A component contained in the new hypersurface stays unchanged. On any other component the dimension drops by one and the sum of the resulting degrees is at most $4\deg X$ by projective Bézout after closure. The sum cannot increase from its initial value $4^N$. The equations have rational coefficients, so every conjugate of the algebraic maximum occurs among the component values. This proves the degree bound.

## Formal verification scope

The [nine Lean lemmas](../proofs/mo-149104-facet-variation.lean) verify the differentiation and algebra behind (1), balanced variations, the volume increase from the centroid gap and error estimates, and the uniqueness of a slack upper bound given the stated geometric inputs. They also check a reflection inequality when an offset vanishes. The geometric inputs, realization, compactness and algebraic degree argument remain written mathematics.
