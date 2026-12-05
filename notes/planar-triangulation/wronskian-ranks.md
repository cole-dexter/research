# Distinct sums and the ranks of two planar restriction kernels

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let A,B be finite noncollinear sets in their common difference lattice Λ, after translation, with I the occupied strict interior of A and Q=conv B. Let g be the generic Laurent polynomial with support B over K=ℂ(t_b:b∈B), and V_S the K-span of the monomials of a support S. Write e=dim(V_A∩(g)) and i=dim(V_I∩(g)). The [two-curve interpolation estimate](cross-sections.md#a-test-using-all-four-ranks-when-translates-are-present) uses both of these numbers for the [Matolcsi–Ruzsa planar triangulation conjecture](https://doi.org/10.1007/s00454-019-00131-9). We bound them by simultaneous planar containment, allowing correlations between different supporting directions and between the two kernels. A separate [convex-layer proof](https://github.com/cole-dexter/research/pull/118) subsequently established the unrestricted conjecture. The present note records the restriction-rank theorem independently of that proof.

For j≥1 and 0≤l≤j let D_{j,l} be the convex hull of sums of j **distinct sites of A** at least l of which belong to I. Let E_{j,l} consist of lattice shifts z such that z+jQ ⊂ D_{j,l}; if there are no allowable sums, it is empty. All these are determined by the original sets. For j=1,l=0 this counts the feasible exponents of a quotient by g. For larger j it constrains an entire subspace.

**Theorem.** Whenever 1≤j≤e and 0≤l≤min(j,i),
$$
   |E_{j,l}|\ \ge\ 1+j(e-j)-l\max(0,e-i-j+l).                  \tag{1}
$$
In particular |E_{j,0}|≥1+j(e−j). This bound is sharp simultaneously at every j≤e for strictly nested polygons with arbitrarily large e, as shown below. Each nonempty E_{j,l} also implies that conv A contains a translate of −jQ/(|A|−j). Indeed the complementary sum of the other |A|−j sites lies in (|A|−j)conv A. Reflect D_{j,l} about the sum of all sites of A and use this inclusion. Here e<|A| since individual Laurent monomials are units and g is not.

## A Wronskian in the Laurent ring

By Newton additivity all quotients of elements of either kernel have support in the finite lattice erosion (conv A⊖Q)∩Λ. In lattice coordinates take a derivation D with D(Xᵃ)=λ(a)Xᵃ, where λ is an integral linear functional taking distinct values on each of the two finite sets of possible exponents (the quotients and A). D fixes coefficients. Define W(f₁,…,fⱼ) as the determinant of the j by j matrix of successive derivatives of orders zero through j−1. The Leibniz rule gives
$$
            W(gf_1,\ldots,gf_j)=g^j W(f_1,\ldots,f_j).
$$
Indeed the left derivative rows arise from the right derivative rows by a lower triangular transformation with diagonal g.

Cauchy–Binet expands each Wronskian into terms indexed by j distinct sites, with coefficient the corresponding coefficient-matrix minor times a nonzero Vandermonde determinant in their λ-values. For any j independent elements the Wronskian is nonzero. To see this, choose a second linear functional with distinct weights on the support and take a basis in echelon form with distinct leading monomials. The determinant of their leading derivatives is a nonzero Vandermonde times the product of leading coefficients. All other terms have smaller total weight. A change of basis multiplies the result by a nonzero scalar. The argument remains valid over an algebraic closure of K.

On a j-dimensional subspace of quotients whose multiples include l independent elements supported on I, choose those l as part of a basis after multiplication. Every nonzero determinant term on the product side then uses at least l interior sites. Consequently
$$
       jQ+\operatorname{Newt} W(f_1,\ldots,f_j)\subseteq D_{j,l}.
$$
Every coefficient of the quotient Wronskian outside E_{j,l} vanishes.

For l=0 there is an elementary count. Choose an echelon basis of the entire e-dimensional quotient space with distinct leading exponents z₁,…,zₑ in increasing weight order. Every restricted j-sum of these z's is the leading exponent of the Wronskian of the corresponding basis elements, so belongs to E_{j,0}. Start at the first j indices and end at the last j, increasing one index by one at each step while keeping them distinct (move the final index first). This gives 1+j(e−j) strictly increasing sums.

For general l, the Wronskian on j-planes is a linear system in Plücker coordinates without base points, by the same nonvanishing argument. Its map from the Grassmannian has pullback hyperplane bundle equal to the ample Plücker line bundle. Hence the map is finite onto its image: a positive-dimensional projective fiber would contain a curve, on which that bundle cannot have degree zero. This is the standard linear-projection argument for Wronski maps, applied here to a diagonal Laurent derivation. [Eremenko and Gabrielov, *Degrees of real Wronski maps*](https://www.math.purdue.edu/~gabriea/wronski2.pdf)

In the e-dimensional quotient space let U denote the i-dimensional subspace corresponding to the interior kernel. The locus of j-planes V with dim(V∩U)≥l has dimension j(e−j)−l max(0,e−i−j+l). If l≤j+i−e this condition is automatic. Otherwise choose an l-plane in U, contributing l(i−l), and a j-plane containing it, contributing (j−l)(e−j). For a general such choice the intersection is precisely the chosen l-plane, which gives the stated dimension. Its Wronskian image has the same dimension and lies in the projective coefficient space on E_{j,l}. This proves (1).

## Using the bound for the original inequality

For a strict nesting with Q in the larger hull, test candidate pairs e,i against (1). For example E_{2,0} empty forces e≤1, which already proves the desired inequality. The two ranks have different effects if e>1. Let n=|A|, m=|B|, a=|I|, b=I(B) the number of occupied strict interior sites of B, α=(τ(A)+τ(B))/2, and assume both interior counts positive. Put F=n+m−3−e and J=max(a−i+m−2,n−e+b−2). The earlier estimate gives τ(A+B)≥τ(A)+τ(B)+1+min(M,F)+min(M,J), with M at least √(τ(A)τ(B)). Thus if every rank pair permitted by (1) has F≥α and J≥α−1, the full triangulation inequality follows. The exact mixed area and square-root target can also be used directly. Inputs without interior points were settled earlier. [Interpolation estimate](cross-sections.md#a-test-using-all-four-ranks-when-translates-are-present) · [Sufficient condition at e≤1](ordered-restriction-minors.md#rank-and-the-triangulation-inequality)

### A joint obstruction that survives every width comparison

In normalized coordinates take P to have vertices (0,0),(6,0),(0,6). Add all sites of a square grid of radius 1/100 in each coordinate around (2,2). For Q take vertices (1/10,19/10),(37/10,1/10),(19/10,37/10), with all sites of a square grid of radius 1/1000 around its centroid (19/10,19/10). More precisely, scale these coordinates by 1000k for a positive integer k and occupy every lattice site in the corresponding two squares together with the indicated vertices. The full difference lattice is then ℤ². Every Q vertex lies strictly inside P, and both occupied interiors span the plane. Many translations remain possible; for example every integral shift of coordinate magnitudes at most k fits strictly after scaling.

Use the centered normalized coordinates U=2x+y−6 and V=x+2y−6. Write K₂ for D_{2,0}/2. The pair midpoints of the three vertices of P and its centroid include every vertex of the centered hexagon max(|U|,|V|,|U−V|)≤3. All of K₂ lies inside the hexagon of radius 3.015. A pair of vertices has radius three, a pair of core sites has radius at most 0.03, and a vertex and a core site have radius at most (6+0.03)/2.

The transformed Q is a translate of the triangle on (0,0),(5.4,0),(5.4,5.4). Its difference body lies strictly inside the hexagon of radius six. Thus the width of Q in **every** direction is strictly smaller than that of K₂. Nevertheless, for a translate by (u,v) to lie inside a centered hexagon of radius R its three vertices would require u≥−R, v+5.4≤R and u−v+5.4≤R. Together they give 3R≥10.8, requiring R≥3.6. It follows that E_{2,0} is empty, proving the triangulation inequality in this family. This uses three different supporting directions simultaneously.

Nor do the raw counts of occupied parallel lines detect the obstruction. In any direction the small square in B, translated to the center of the square in A, can be enlarged by the integral square [−3,3]² inside the occupied strict interiors of A. In any nonconstant projection that last square projects onto at least seven values. The elementary ordered sumset bound therefore adds at least six projected levels; the three vertices of B add at most three. Both the geometric widths and the occupied row counts are thus consistent with the smaller input in every single direction.

### Sharpness at arbitrarily large kernel dimension

Take any e≥2, H≥2 and M>e²+4e with w=M+e−1 even. Fill B=[0,M]×[0,H] and A₀=[0,w]×[0,H] with all their lattice points. Set A=A₀∪{(w/2,−1),(w/2,H+1)}. Translating B horizontally by (e−1)/2 puts its hull strictly inside conv A. The only feasible lattice quotient shifts have height zero and horizontal coordinate 0 through e−1. Indeed shifts ±1 in height would force a top or bottom edge to fit at a single apex. At height zero the horizontal widths bound the shift, and all the indicated translates actually lie in A. The entire kernel is spanned by the e corresponding monomial multiples of g.

For 1≤j≤e the only possible vertical shift of jQ in D_{j,0} is again zero. Shifts ±1 would require fitting a horizontal edge of length jM at an extreme where every j-sum uses the apex and j−1 distinct outer-row sites of A₀. Their horizontal span is (j−1)(w−j+2)<jM. Larger shifts exceed the vertical extent. Put c=j(j−1)/2. The least j values of x+jy in A are 0,1,…,j−1. The same holds for w−x+jy; in particular w/2−j≥j at the lower apex. Applying these functionals to the two bottom vertices of the shifted jQ gives c≤zₓ≤j(e−1)−c. Conversely each integer in this interval is a sum of j distinct shifts from 0,…,e−1: subtract the staircase 0,…,j−1 and distribute any remaining integer from 0 to j(e−j) into j nondecreasing summands between zero and e−j. For each vertex of Q the j corresponding shifted sites are distinct sites in A, so convexity includes the entire translated jQ in D_{j,0}. The interval contains exactly 1+j(e−j) sites, attaining (1) at l=0 for every admissible j.

The examples and the supporting-direction calculation can be replayed with [the exact checker](../../checks/planar-triangulation/wronskian_ranks.py). The proofs of the Laurent and Grassmannian statements above are written arguments.
