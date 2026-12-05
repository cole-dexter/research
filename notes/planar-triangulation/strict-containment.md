# A counterexample requires a translate strictly inside the other hull

**Cole Dexter and GPT 6.2 Astra. technical note, December 2, 2026.**

Let $A,B$ be finite noncollinear sets in the real plane. The planar triangulation inequality holds whenever neither hull has a translate contained in the strict interior of the other. In particular, it holds if the widths of the two hulls agree in any one direction. Boundary and interior sites of either input may be missing. This extends the [incomparable-hull theorem](cross-sections.md) to pairs that can fit after translation only while touching. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

## The equal-width estimate

Use the [shared-lattice reduction for counterexamples](shared-difference-rigidity.md). A single invertible linear change and separate translations preserve all three triangle counts, strict containment, and equality of widths in a corresponding dual direction. It suffices to rule out failure when both supports generate the same planar difference lattice. If the hulls are incomparable apply the incomparable-hull theorem. If they coincide after translation apply the original common-hull theorem. Otherwise place the smaller hull $Q$ of $B$ in the larger hull $P$ of $A$ up to translation. If no *lattice* translate fits, both generic restriction kernels vanish and the [full and interior interpolation argument](cross-sections.md#interior-interpolation-removes-the-boundary-condition) applies. Assume there is a lattice translate. If either input has no strict interior sites, use the [boundary theorem](boundary-summand.md). [Böröczky et al., Theorem 2](https://arxiv.org/abs/1812.04117)

Let $n,m$ count sites, $i,j>0$ count occupied strict interior sites and $a=n-i,b=m-j$ count occupied boundary sites. Put $T=n+i-2$, $t=m+j-2$ and $\alpha=(T+t)/2$. Measure area in units of a lattice cell. Let $M=\operatorname{area}(P+Q)-\operatorname{area}(P)-\operatorname{area}(Q)$ and $D=2\operatorname{area}(P)+2\operatorname{area}(Q)-T-t$. By Pick's theorem each missing lattice boundary site contributes one to $D$ and each missing interior site contributes two. If $E=b_{A+B}-a-b$ is the occupied boundary excess, then $E\le D$. Indeed the full lattice boundary lengths of $P$ and $Q$ add on $P+Q$. Thus the excess is at most the total number of missing input boundary sites.

Suppose some fixed projection sends both polygons to intervals of equal positive length. Then $M\ge\alpha+D/2$. To see this, align their projection intervals $[0,w]$ by translation. The section of $P+Q$ at $2y$ contains the sum of the two parallel section intervals at $y$; its length is at least the sum of their lengths. Integration gives $\operatorname{area}(P+Q)\ge2(\operatorname{area}(P)+\operatorname{area}(Q))$. This is the classical equal-projection Bonnesen argument. [Grynkiewicz and Serra, Theorem 2.2](https://arxiv.org/abs/0710.3127)

Write $V_A$ for the Laurent monomial span of $A$, take a general Laurent polynomial $h$ on $B$, and put $e=\dim(V_A\cap(h))$. For any nonzero multiple $hz\in V_A$, its quotient has Newton polygon in the erosion $P\ominus Q$. Equal widths force that erosion into one line of constant projection height. All quotient exponents therefore have the same height, common to every multiple. The upper face of $hz$ is the product of $z$ with the nonzero upper face of $h$. Since the Laurent ring is a domain, taking this face is an injective linear map on the multiple space (using the fixed top height). Its image is supported on the upper occupied face of $A$. The same applies at the lower face. These faces are disjoint, so $2e\le a$. The generic polynomial on $A$ has no nonzero multiple supported in $B$ since the larger polygon cannot be translated into the smaller one.

Apply the two interpolation inequalities from [the proof for general restriction kernels](cross-sections.md). Write $C=A+B$, and put $F=\min(M,n+m-3-e)$ and $J=\min(M,n-e+j-2)$. Then
$$
 |C|\ge n+m-1+F,\qquad I(C)\ge i+j+J.
$$
Here the second estimate uses just the product of the full $A$ code with the interior $B$ code. The preceding bounds give
$$
 F\ge\alpha+\tfrac12\min(D,b-2),\qquad J\ge\alpha-b/2 .
$$
If $D\le b-2$, the cardinality identity $\tau(C)\ge T+t+2F-E$ gives $\tau(C)\ge2(T+t)$ because $E\le D$. If $D\ge b-2$, adding the two code bounds gives $\tau(C)\ge T+t+1+F+J\ge2(T+t)$. Both imply the original inequality by AM–GM. The stronger $2(T+t)$ conclusion here concerns the indicated integral, proper-containment, positive-interior case. The reduction to a lattice transports any failure of the original inequality.

## Erosion with empty interior

For full-dimensional polygons there is a translate of $Q$ contained in the open interior of $P$ precisely when the real erosion $Z=P\ominus Q$ has interior. Indeed the inequalities defining $Z$ are the finitely many facet inequalities of $P$, with the supporting value of $Q$ subtracted. A strictly feasible shift gives a ball of feasible shifts, and a point interior to $Z$ satisfies every nonzero facet inequality strictly.

Empty $Z$ is the incomparable case in this orientation. If $Z$ is a segment of positive length, take a point in its relative interior. The active facet normals are perpendicular to the segment. Both opposite signs must occur, since otherwise a small transverse step leaves all constraints strict. Thus two opposite support gaps vanish, which gives equal projection widths. If $Z$ is a point, there is at most one lattice shift and hence $e\le1$ by Newton additivity. Since $P$ properly contains a translate of $Q$, the reverse restriction kernel is zero. For the equal-hull case the original theorem applies separately.

In the one-point case $M\ge\sqrt{Tt}$ by mixed area and Pick. The full code term satisfies $F\ge\sqrt{Tt}$ since $n+m-4\ge\alpha$. Let $e_I$ be the dimension of the multiples supported in the occupied interior of $A$; $e_I\le e\le1$. The interior interpolation term is at least
$$
 \min\bigl(M,\max(i-e_I+m-2,\ n-e+j-2)\bigr)\ge\sqrt{Tt}-1
$$
by averaging. The extra one in $\tau(C)\ge T+t+1+F+J$ covers this loss. This exhausts real erosions with empty interior. In particular any strict failure has a translate of the smaller hull lying strictly inside the larger and has strictly larger width on the larger side in every direction.

A separate test can apply even to two-dimensional real erosions. If no lattice shift puts $Q$ strictly inside $P$, then $e_I=0$. The map taking a multiple of $h$ in $V_A$ to its occupied boundary coefficients has kernel of dimension $e_I$, so $e\le a$. Thus $F\ge\min(M,i+m-3)$ and the interior code using $A^\circ$ and $B$ gives $J\ge\min(M,i+m-2)$. Hence $i+m-2\ge\sqrt{Tt}$ suffices, in particular whenever $a\le b$.

## Verification

Two independent mathematical reviews checked the restriction kernels, the width argument and the classification of possible contacts. The underlying interpolation and geometry are written proofs. The companion [Lean arithmetic](../../proofs/planar-triangulation/ProjectionWidth.lean) checks the two deficit cases and the last one-unit deduction. The [generic-polynomial derivative argument](sparse-restriction.md) bounds restriction kernels for a sparse nested companion.
