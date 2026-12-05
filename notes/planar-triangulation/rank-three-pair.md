# Two summands of rational affine rank at least three

**Cole Dexter and GPT 6.2 Astra. Technical note, December 2, 2026.**

**Theorem.** Let A and B be finite noncollinear subsets of the plane. If the two rational vector spaces spanned by A−A and by B−B each have dimension at least three, then
$$
\sqrt{\tau(A+B)}\ge \sqrt{\tau(A)}+\sqrt{\tau(B)},\qquad \tau(X)=|X|+I(X)-2,
$$
where I counts occupied strictly interior sites. In particular any counterexample has a summand affinely equivalent to a subset of the integer lattice. In the range |A|≥4(|B|−3), with |A|≥|B|, the result requires only B to have rational difference rank at least three. The underlying problem is Conjecture 1 of Böröczky, Matolcsi, Ruzsa, Santos and Serra. [Source](https://doi.org/10.1007/s00454-019-00131-9)

We use two inequalities of Gardner and Gronchi. For a fixed m-site set B of rational difference rank at least three and any nonempty q-site test S, set M=m−3. Packing S's finitely many cosets of the difference group of B into that group far apart preserves both cardinalities. In a basis of the free abelian group one can project generically to the three-dimensional integer lattice, preserving all tested sums and three independent differences of B. The finitely many unwanted collisions and the vanishing of the chosen determinant are proper algebraic conditions on the entries of the projection. Every claim about interiors is made in the original real plane. [Gardner and Gronchi, Theorems 5.1 and 6.6](https://doi.org/10.1090/S0002-9947-01-02763-5).

## The three-row range of the long simplex

In dimension three, Theorem 5.1 minimizes |S+B| by using the long simplex consisting of (0,0,0),…,(M,0,0),(0,1,0),(0,0,1) and the initial q points of the nonnegative lattice ordered by x+M(y+z), breaking ties in descending lexicographic order. For q≤M+1 all q points are on the first axis, giving
$$|S+B|\ge M+3q.\tag{1}$$
For M≤q≤4M we have the additional lower bound
$$ |S+B|\ge 2(q+M).\tag{2}$$
At q=M or M+1, (1) suffices. At q=M+2 the two occupied rows are the axis segment and (0,1,0); their sum with the simplex has 4M+5 sites. At q=m+h=M+3+h, 0≤h≤3M−3, the test set has three occupied rows. Write h=3j+e, e∈{0,1,2}; s₀,s₁,s₂ are respectively j+1 for the first e indices and j for the rest. The row lengths are M+1+s₀, 1+s₁, 1+s₂. Indeed each weight from M+1 through 2M−1 contributes an additional point on each of the three rows, first the axis, then the row with y=1, then the row with z=1. The six sum rows have lengths 2M+1+s₀, M+1+s₀, M+1+s₀, 1+s₁, 1+s₁ and 1+s₂. Their sum is 4M+6+3s₀+2s₁+s₂≥4M+6+2h. This proves (2). In particular throughout 1≤q≤4M,
$$|S+B|\ge\min\{M+3q,\ 2(q+M)\}.\tag{3}$$

For q≥4M, write r=q/M, c=6^(−1/3) and G(r)=(r^(1/3)+c)³−r. Theorem 6.6 gives |S+B|≥q+MG(r). Put
$$ L(r)=(G(r)-1)/\sqrt r=3cr^{1/6}+3c^2r^{-1/6}-(5/6)r^{-1/2}.$$
This is increasing for r≥1: the derivative of the sum of the first two terms has the sign of r^(1/3)−c>0 and the last term is increasing. We use the rational bounds
$$L(4)>19/8,\qquad L(5)>99/40.\tag{4}$$
To verify them, write G(r)=(3w²+3w+1)/6 with w=(6r)^(1/3). At r=4 use w>72/25. At r=5 use w>3107/1000 and √5<161/72. The accompanying rational checker verifies these strict comparisons. Thus (2), the arithmetic–geometric mean inequality and (4) imply
$$ |S+B|\ge q+M+2\sqrt{qM}\qquad(q\ge M).\tag{5}$$

## Comparable sizes

Write n=|A|≥m=|B|, i=I(A), j=I(B), b_A=n−i, b_B=m−j, Δ=n−m. Write C=A+B. Both b_A,b_B≥3. If either input has zero occupied interiors, use the [boundary-summand theorem](boundary-summand.md). If m≤6, the result is already covered: summands with one or two occupied interiors have dedicated general theorems, those with zero were just covered, and m=6 with three is the six-site theorem. [One interior site](one-interior.md) · [Two interior sites](two-interior-summand.md) · [Six-site summands](six-site-summand.md) Hence we may take m≥7 and i,j>0.

Suppose n≤4M. Equation (2) gives |C|≥2(n+m)−6. We show I(C)≥2(i+j), which yields τ(C)≥2(τ(A)+τ(B))≥(√τ(A)+√τ(B))². First try A's i interior sites plus B. If Δ+2b_B−b_A≥3 then the first arm M+3i in (3) is at least 2(i+j), and the second arm 2(i+M) always suffices since j≤M. Otherwise use the j interior sites of B plus A, with A now playing the full-dimensional role in (1). Indeed j≤m−3≤n−3, so I(C)≥n−3+3j, which suffices if 2b_A−b_B−Δ≥3. Both displayed conditions cannot fail: multiplying the first alleged strict reverse inequality by two and adding the second would give Δ+3b_B<9. All these sums of interior sites lie in the interior of the physical sum hull.

In particular for equal sizes n=m this conclusion needs only the rank-three condition on whichever summand has **more occupied boundary sites** (either in a tie). That summand is used in both estimates: for the full sum use (2) at q=m, and for the interior count use (1) with q=m−min(b_A,b_B), since q≤m−3. In this case we obtain the stronger τ(C)≥2(τ(A)+τ(B)). The long-simplex calculation at equal sizes also holds for m=4,5,6, when q=m≤4M. If both summands have only boundary sites use the original boundary result, including its strengthened estimate when their common size is at least four. The m=3 equal case cannot have rational affine rank three.

## All larger ratios

Suppose r=n/M≥4, and write L=L(r), a=i/n. By the continuous Gardner–Gronchi bound,
$$ |C|\ge n+M+L\sqrt{nM}.\tag{6}$$
The desired mixed gain is τ(C)−τ(A)≥τ(B)+2√(τ(A)τ(B)), where τ(A)=n+i−2 and τ(B)=M+j+1≤2M+1.

If a≤1/4, add the j≥1 interior sites of B to A. The ordinary ordered sumset inequality gives I(C)≥n+j−1, with no rank condition on A. Subtracting τ(A)+τ(B) from the combined bound yields a surplus at least
$$ (3/4)n+L\sqrt{nM}-2. $$
After dividing by √(nM), this is at least (3/4)√r+19/8−2/√(nM)≥29/8, since M≥4 and n≥4M. On the other hand
$$
2\sqrt{\tau(A)\tau(B)/(nM)}\le2\sqrt{(5/4)(9/4)}<29/8.
$$

If a≥1/4, then i≥M, so (5) with the i interior sites of A gives I(C)≥i+M+2√(iM). It suffices to show
$$ (L+2\sqrt a)\sqrt{nM}\ge1+2\sqrt{(n+i-2)(2M+1)}.\tag{7}$$
For 1/4≤a≤1 and M≥4,
$$2\sqrt{(1+a)(2+1/M)}-2\sqrt a\le3\sqrt{1+a}-2\sqrt a\le59/25.$$
Indeed the derivative of the latter function has the sign of 5a−4, and both endpoint values 3√5/2−1 and 3√2−2 are below 59/25.

When 4≤r≤5, replacing n+i by n+i−2 saves at least
$$
2\sqrt{(2M+1)/(n+i)}\ge2/\sqrt5\ge8/9
$$
in the cross term. Therefore the remaining unit correction in (7), after normalization, is at most 1/(9√(nM))≤1/72<19/8−59/25. When r≥5, simply bound the entire unit after this normalization by 1/(4√5)<9/80<99/40−59/25. In both cases (4) proves (7). This completes the theorem.

Only the cardinality estimates were transferred to the three-dimensional lattice. A genuine rank-two summand can have two-dimensional sumset growth below these cardinality bounds; the theorem does not settle that residual case.

## Real configurations reduce to integer configurations

**Corollary.** Conjecture 1 for all finite noncollinear planar subsets of the reals is equivalent to its restriction to two finite subsets of the *same* integer lattice. If it fails at a real pair of cardinalities n,m, then it fails at an integer pair of those cardinalities.

Indeed any failing pair has at least one summand of rational difference rank two, as noncollinearity rules out smaller rank. The previously proved [integer-model criterion](lattice-models.md#when-a-counterexample-transfers-to-integers) applies to it. To recall why, use two real-linearly independent differences of that summand as a coordinate basis. Every shared edge then has rational slope, including the vertical direction. On the rational span of the finitely many scalar coordinates of both summands choose a rational-linear scalar functional arbitrarily close to the identity and taking rational values. Apply it to each coordinate. This preserves sums and all finite distinctions. By closeness, occupied strict interior sites stay interior. Moreover, the rational-slope relations along each shared edge stay valid, and all nonface sites keep strict separation for its nearby normal. Thus all old positive edge-excess terms survive, where the contribution along an edge normal is the number of distinct face sums minus the two face cardinalities plus one. It follows that total boundary excess b_C−b_A−b_B does not decrease. Any increase in τ(C) is consequently at most the combined increases in τ(A) and τ(B), while the square-root target increases by at least that combined amount. A strict failure persists. Finally clear the common denominator. The reverse implication follows from inclusion. This preserves a strict inequality and the cardinalities; the three triangulation counts need not be preserved individually. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.


## Relation to earlier results

Gardner and Gronchi’s Theorem 3.2 and Corollary 3.3 give an additive integer model for cardinalities and specified affine dimensions. The triangulation statistic also needs the number of occupied boundary points. Böröczky and coauthors count the exposed face sums just before equation (5) of the journal article. The strict-counterexample transfer above uses that observation to compare changes in boundary excess under approximation. The source and citation review on December 2, 2026 found no earlier statement of this unconditional equivalence for the triangulation conjecture. [Gardner–Gronchi](https://doi.org/10.1090/S0002-9947-01-02763-5) · [Böröczky, Matolcsi, Ruzsa, Santos and Serra, accepted text, pp. 2–3](https://upcommons.upc.edu/bitstreams/26de5f38-8c68-4536-a7a6-2656df81226f/download#page=3)

## Verification

The standard-library checker verifies the rational comparisons in (4), both endpoint comparisons for the density variable, and both unit-correction bounds. It also independently orders lattice sites and forms all 8,320 tested long-simplex sumsets for 1≤M≤64 and 1≤q≤4M. The six-row formula above covers all M by proof. [Exact checker](../../checks/planar-triangulation/check_rank_three_pair.py)

The companion Lean 4.33.1 file kernel-checks the monotonicity of L after the substitution x=r^(1/6), the interior-density comparison on the entire real interval, and both mixed-gain comparisons for n≥4M. The geometric sumset bounds are hypotheses of the scalar comparisons; the arithmetic and the written geometric argument have separate scopes. All four Lean theorems pass with warnings treated as errors and list only propext, Classical.choice and Quot.sound. [Formal arithmetic](../../proofs/planar-triangulation/RankThreePair.lean)
