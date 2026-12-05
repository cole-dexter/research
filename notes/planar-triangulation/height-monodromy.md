# Equal occupied row counts and a missing height in the smaller polygon

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let finite noncollinear planar sets A and B occupy a common rank-two difference lattice after translation, with a translate of conv B strictly inside conv A. Use a primitive lattice height in any direction. Suppose A and B occupy equally many heights, and B omits at least one lattice height strictly between its lowest and highest. Then the planar triangulation inequality holds. Horizontal fiber sizes and their spacings are unrestricted. The [previous fiber bound](height-multiplicity.md) treats fewer occupied heights in A and also some equal-height-count pairs. Here the gap in B suffices even if all occupied rows of A are large. The [common-lattice and strict-nesting reductions](strict-containment.md) describe how this case enters the [original planar conjecture](https://doi.org/10.1007/s00454-019-00131-9). The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

## A generic proper factor would have no missing coefficient

Use unimodular variables X,Y for horizontal position and height. Let K=ℂ(t_b:b∈B) with independent generic coefficients, and let g be the associated Laurent polynomial. Write s for the common number of occupied heights. Suppose a nonzero Laurent multiple f of g is supported on A. By [height sparsity](height-multiplicity.md#evaluation-at-independent-roots), all s heights of A must occur in f. Over K(X), clear the lowest Y-power of each polynomial and divide by its leading coefficient to get monic polynomials G and F with nonzero constant terms and G dividing F. Their respective degrees d and e are the lattice widths of B and A. Strict containment gives e>d. Both the A and the B heights have gcd of differences one: the difference group of each generates the common lattice, on which the chosen height is primitive. If s=2 this forces both widths to be one, so the hypotheses require s≥3.

Work over L=ℂ(X). The s−1 normalized nonleading nonzero coefficients of G are algebraically independent over L by the row-coefficient argument in the previous note. Put E=L(f₁,…,f_{s−1}), where the fⱼ are the normalized nonleading nonzero coefficients of F. The coefficients of G are elementary symmetric functions of roots selected from F, so they are algebraic over E. Indeed, take the splitting field of F over E inside an algebraic closure of K(X). It contains every such root and the coefficients of G. Hence the transcendence degree of E over L is at least s−1; its s−1 generators fⱼ are algebraically independent.

The roots of F have full symmetric Galois group over E. To see the applicable classical monodromy statement, write 0=a₀<a₁<⋯<a_{s−1}=e for the heights after translation. The map from the multiplicative group to projective space with coordinates [1:Y^a₁:⋯:Y^e] is birational onto its image, since the exponents generate the full integer group. Its closure is an irreducible nondegenerate curve of degree e: homogenizing gives sections of degree e on the projective line without a common zero, and the map has degree one. A general hyperplane meets it in e distinct torus points. In characteristic zero the monodromy of a general hyperplane pencil on such a curve is the full symmetric group; the group of general hyperplane sections contains this pencil subgroup. This is the classical uniform position principle in the formulation of [Pirola and Schlesinger, *Monodromy of Projective Curves*](https://arxiv.org/abs/math/0312375). The generic hyperplane in the leading-coefficient chart gives the generic monic F. Its coefficients are algebraically independent even over ℂ(X), so adjoining the independent transcendental X to the complex generic coefficient field preserves the group. We use this over E, without claiming that the full permutation group fixes the coefficients of G.

Because B skips a height, some elementary symmetric function of order k with 1≤k≤d−1 vanishes on the d roots of G. Every d-element subset of the distinct roots of F is a Galois conjugate of this particular subset. Therefore the same symmetric function vanishes on every d-subset. Fix any d−1 roots U, and use two distinct outside roots r and s, possible since e>d. The difference of the two zero symmetric functions on U∪{r} and U∪{s} equals (r−s) times the elementary symmetric function of order k−1 on U. Iterating implies the order-zero function vanishes, contrary to its value one. Thus there is no nonzero multiple with support in A. The zero restriction kernel gives the claimed triangulation inequality by [the two-curve interpolation estimate](sparse-restriction.md#an-incidence-bound-and-two-consequences-for-arbitrary-real-inputs).

For example, let N≥2. At heights 0 and 5 in B take all integer abscissae in [−N,N], and at heights 1 and 3 take [−N+1,N−1]. In A take [−3N,3N] at zero, [−4N,4N] at heights 24N,24N+1, and [−12N,12N] at height 48N+1. Both difference groups are the integer lattice, and conv B translates strictly inside conv A. Every A fiber is larger than any B fiber. Their four occupied heights satisfy the hypothesis because B skips two intermediate heights. The [exact replay](../../checks/planar-triangulation/height_monodromy.py) checks that no linear combination of the four Y-powers of A vanishes for representative specializations of the cutter, and directly verifies the sumsets.

## A criterion with a nonzero interior restriction kernel

This calculation does not require equal row counts or the vanishing just proved. Let I be the occupied strict interior of A, i=|I|≥1, and let H be the occupied strict interior of B, with k=|H|≥2, p=k−1, b=|B|−k, m=|B| and t=τ(B)=b+2p. Put n=|A|, C=A+B, y=I(C)−i where I(C) denotes the occupied strict interior count, and U=|A+H|−n. Write e_I for the dimension of the kernel on I for the generic cutter g. Then
$$
                   U\ge4p+2e_I
  \quad\Longrightarrow\quad
                   \sqrt{\tau(C)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$

Indeed the mass of the first residue layer of I is u=i−e_I. It is positive since the monomial of any single site has nonzero restriction. For h=m−3 and L=min(2 area(conv B),2h+1), in fundamental-cell units, the first layer charge is at least min(L,h+u); the remaining budget is at least u. The physical inclusion I+B⊂Cº allows budget y. Hence u≤max(y−L,(y−h)/2). Pick's formula and Scott's lattice boundary estimate give L≥max(t,2b−8) as used in the [interior-layer proof](collinear-interior-summand.md). Define
$$
 J=1+\tfrac12\big((y-p)^2/t-y+4p\big).
$$
The exact differences from the two upper bounds for u are
$$
 J-(y-h)/2=(y-p-t)^2/(2t)+p/2,
 \qquad
 J-(y-L)=(y-p-3t/2)^2/(2t)+L-t+(2p-b+8)/8.
$$
Both are nonnegative since L−t≥max(0,b−2p−8). Also A+H⊂Cº gives n≤i+y−U. The proposed criterion now implies τ(A)≤2u+y−4p−2≤(y−p)²/t. The occupied boundary of C has at least the sum of both input boundary counts. As a result τ(C)−τ(A)−t≥2(y−p)>0, yielding the assertion. [Boundary identity and preceding growth estimates](edge-excess.md)

The [weighted fiber bounds](height-multiplicity.md#weighted-fibers-and-nested-planar-inputs) give coordinate-based upper bounds on e_I in this test, without evaluating a generic restriction matrix. In particular e_I=0 if I occupies fewer rows than B, which holds whenever the number of occupied A rows exceeds that of B by at most one. For noncollinear H, Gardner and Gronchi's planar bound yields U≥√(2(p−1)n)+(p−1)/2, so in this last case n≥(7p+1)²/(8(p−1)) is sufficient. The [collinear-interior theorem](collinear-interior-summand.md) already covers collinear H. [Gardner and Gronchi, Theorem 6.6](https://doi.org/10.1090/S0002-9947-01-02763-5)
