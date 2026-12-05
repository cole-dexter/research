# The planar triangulation inequality with a six-point summand

Cole Dexter and GPT 6.2 Astra · research note

**Theorem.** For finite noncollinear sets $A,B\subset\mathbb R^2$, if $\min(|A|,|B|)\le6$, then
$$
\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
The quantity $\tau(S)=|S|+I(S)-2$ counts triangles in a triangulation using all sites, where $I(S)$ counts sites strictly inside the convex hull. The source conjecture has no cardinality restriction. [Böröczky, Matolcsi, Ruzsa, Santos and Serra, Conjecture 1](https://arxiv.org/abs/1812.04117)

## Proof

Exchange the sets if necessary. The previous theorem covers $|B|\le5$. Suppose $|B|=6$. A two-dimensional hull has at least three vertices, so $I(B)\in\{0,1,2,3\}$. The boundary-summand theorem applies at zero and the one-interior theorem applies at one. [Five-point result](five-point-summand.md) · [Boundary case](small-boundary.md) · [One interior site](one-interior.md)

For $I(B)=2$ the target has $\tau(B)=6$. Four collinear sites force the two remaining sites onto opposite sides of the line. One-dimensional growth in both transverse directions then yields the required bound for every companion. If there are no four collinear sites, a chord projection produces five heights that cannot fit in a six-term arithmetic progression. The geometric lemma proves this for real coordinates by an allowable-sequence argument, affine linear equations and a finite grid classification. Compressing the projected fibers and transferring the resulting integer growth bound proves the target. [Four collinear sites](six-site-four-collinear.md) · [Choice of direction](six-site-two-interiors.md) · [Growth estimate and transfer, Theorem 2](sidon-projection.md)

For $I(B)=3$ the target has $\tau(B)=7$. If the differences of $B$ span at least three dimensions over $\mathbb Q$, apply Gardner and Gronchi’s lattice growth theorem after a cardinality-preserving lift. The rank is at least two by noncollinearity. In the remaining rank-two case, choose a basis of the difference lattice. Every chord projection is, up to a change of scale and origin, an integer determinant functional in that basis. Every set of five distinct heights can therefore be normalized to minimum zero and greatest common divisor one. [Rank-three proof, including small cardinalities](six-site-rational-rank.md) · [Gardner and Gronchi](https://doi.org/10.1090/S0002-9947-01-02763-5)

If one five-height projection has normalized diameter at least eight, the one-dimensional sumset and layer bounds imply the result for every real $A$. Otherwise the exhaustive affine classification gives two possible shapes. With the three hull vertices as a barycentric frame their three interior numerator triples are either $(1,2,4),(2,4,1),(4,1,2)$ or $(1,1,5),(2,2,3),(3,3,1)$, in both cases over the common denominator seven. The classification allows four collinear sites. [Wide projection](six-triangle-width.md) · [Eight-slot classification](six-triangle-classification.md)

For the cyclic triples, compress the fibers of $A$ and its occupied interior simultaneously. The sum hull contains translates of the interior of either summand. The two induced row constraints give an integer recurrence for the joint growth whose upper bound is exactly strong enough for $\tau(B)=7$. In the collinear-triples class the corresponding scalar bound has exceptional maximizing profiles. Equality of their consecutive row budgets forces the greatest occupied height of $A$ to equal the height of a strictly interior point of $A$. This is impossible for a nonzero linear height. These arguments apply to arbitrary real companions and exhaust the cases. [Cyclic proof](six-triangle-classification.md) · [Collinear-interior proof and exceptional profiles](six-triangle-progression.md)

## Verification and priority

The geometric reductions, the passage from point counts to triangulations, and the infinite inductions have written proofs. The finite classifications and initial conditions have exact integer or rational checkers. The six-slot geometry was independently checked by an allowable-sequence enumeration, affine intersections by Cramer's rule, and an unlabeled grid. A second eight-slot enumeration starts by choosing hull vertices and independently recovers the same two affine classes from 141,480 configurations. These are exhaustive *normalized* searches backed by the reductions above. [Verification commands](../../checks/planar-triangulation/six_triangle/README.md) · [Independent six-slot audit](../../checks/planar-triangulation/six_site_audit/review.md)

Lean verifies the scalar layer bound used for two interior sites. The full six-site geometric theorem is a written and computationally checked proof. [Lean source](../../proofs/planar-triangulation/SixSiteBudget.lean)

The source paper proves the three-point case and other cases with geometric hypotheses. Serra’s 2021 abstract announces progress without specifying a six-point theorem. Searches by title, authors and conjecture formulation in public papers and citations located no prior arbitrary-companion six-point result. These sources do not settle priority over unpublished or unindexed work. Haase, Nill, Paffenholz and Santos prove integer decomposition for suitable pairs of saturated lattice polygons with compatible normal fans. Here the other summand is an arbitrary finite set. [Source paper](https://arxiv.org/abs/1812.04117) · [Serra, CANT abstract](https://www.theoryofnumbers.com/cant/CANT2021-abstracts.pdf#page=30) · [Lattice polygon theorem](https://arxiv.org/abs/0711.4393)

Further work on the unrestricted question must control summands of unbounded size. The joint compression proof identifies one geometric constraint that a scalar bound alone loses. The separate large-doubling theorem already applies to arbitrarily large summands. [Large-doubling theorem](large-doubling.md)
