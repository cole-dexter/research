# Two interior sites and arbitrarily many boundary sites

proof, Cole Dexter and GPT 6.2 Astra, December 2, 2026.

Let B be a finite noncollinear planar set with k sites, exactly two of them strictly interior. For any finite noncollinear A write n=|A|, i=|A_int| and τ(A)=n+i−2. Then τ(B)=k. The target inequality is
$$
 G=\tau(A+B)-\tau(A)\ \ge\ k+2\sqrt{k\tau(A)}.
$$
We characterize the *leading coefficient delivered by the joint fiber inclusions* after fixing a chord direction, and show that a direction with strict leading surplus always exists if k≥52 and B has rational difference rank two. The argument also supplies an obstruction at unbounded k to using a preselected direction.

## Intrinsic lattice and the projected data

Translate B into its difference group Γ. In this note Γ has rank two; since B is noncollinear, the images of a group basis are real-linearly independent, hence Γ is a planar lattice. Choose a primitive lattice vector u parallel to a chord through two sites; choose a lattice basis beginning with u. Write y for the second coordinate. Translate the smallest height of B to zero, and let d be the largest. Every occupied horizontal row of B, with s sites, compresses to the row of integer x coordinates 0,…,s−1. Write D for this compressed set, R for the separately compressed strict interior of B, Q=conv D and a=2 area(Q) in these unit-lattice coordinates. In particular R⊂D, with all heights strictly between 0 and d. The spine (0,0)…(0,d) lies in Q and some row contains (1,t), since the direction was a chord. Thus a≥d. The difference group of D is all of ℤ²: a repeated row gives (1,0), and the original heights generate ℤ after taking differences.

For arbitrary finite real A, let U,V be the separately compressed A and A_int. At each real target height, adding two finite ordered fibers of sizes p,q contributes at least p+q−1 points. Consequently the separately compressed total and interior outputs U′,V′ satisfy
$$
 U'\supseteq U+D,\qquad V'\supseteq (V+D)\cup(U+R),\qquad V'\subseteq U'.
$$
We call these the joint inclusions; they include the shifts by all levels in every compressed input row. Write x=|U′|−n, y=|V′|−i and G=x+y. We retain the physical strict exclusion of both extreme heights for the interior input and output. In a real configuration all these requirements hold. The resulting inequalities can also be studied on abstract output data, for which physical realizability is never presumed.

## Sharp leading coefficient of these inclusions

For *fixed* B and direction, all such data satisfy
$$
 \liminf_{n\to\infty}\big(\sqrt{\tau(A)+G}-\sqrt{\tau(A)}\big)\ge\sqrt a .
$$
The minimum limiting value for the relaxed inclusions, along a sequence of physical A with possibly abstract outputs, is exactly √a.

Indeed D generates ℤ². Ruzsa's asymptotic vertex isoperimetric bound gives, uniformly over arbitrary m-site S in ℤ²,
$$
 |S+D|-m\ \ge\big(\sqrt{2a}-o(1)\big)\sqrt m .
$$
The same estimate applies to sets of compressed heights in real cosets of ℤ. Translate their finitely many ℤ²-coset pieces to mutually distant positions inside ℤ², separating the D-enlargements. This preserves both cardinalities. If the square-root increment stays bounded, G=O(√n). Since V′ contains U+R and R is nonempty, n−i≤y≤G, and i=n−O(√n). Apply the expansion estimate separately to U and V and divide the sum of their gains by √(τ(A)+G)+√τ(A)=(2+o(1))√(2n). This proves the bound, including arbitrary noncollinear real companions. [Ruzsa, *Sets of sums and commutative graphs*, Theorems 3.2 and 3.3, pp. 131–132](https://real-j.mtak.hu/5473/1/StudScientMath_30.pdf#page=134)

For matching data take S=mQ∩ℤ². Its horizontal fibers are initial integer intervals because Q contains its entire spine. Enclose S in the strict interior of a triangle with three new lattice vertices at distinct heights, all outside [0,md] (for instance (-L,-L),(L,-2L),(0,2L) for enormous L). Let A consist of S and these three vertices. Then n=|S|+3, i=|S|, U=S∪E and V=S, where E has the three new heights with x=0. Set
$$
 U'=(S\cup E)+D,\qquad V'=(S+D)\cup(E+R).
$$
These outputs are horizontally compressed and satisfy all the joint inclusions. The largest and smallest heights of U′ lie strictly outside V′, since R uses only strictly intermediate heights of D and all the anchors lie outside the input height range. With N_m=|mQ∩ℤ²|, one has S+D⊂(m+1)Q∩ℤ², |U′|≤N_(m+1)+3k and |V′|≤N_(m+1)+6. Pick's theorem on the dilates gives N_m=am²/2+O_Q(m) and N_(m+1)−N_m=am+O_Q(1). Thus G≤2am+O_B(1), while τ(A)=am²+O_Q(m). This realizes the sharp limiting value. These output sets need not come from A+B for the *original* B.

In particular, if a<k, these inclusions and both strict extreme-height exclusions admit violations for arbitrarily large A. If a>k, they establish the actual desired inequality against *all sufficiently large* real A for this fixed B. At a=k the leading term alone gives no finite-cardinality sign. The companion threshold obtained this way depends on the fixed summand and direction.

## An arbitrarily large bad direction

For each integer H≥5, take a site of height t for each 0≤t≤H and one additional site at height 1. Start the first H+1 sites at (t(H−t),t); replace the height 2 and height 3 points by (1,t). Place the additional site at (0,1). The arc on the graph of the strictly concave quadratic has all its remaining sites exposed. At the two replaced heights the horizontal segment from x=0 to the chord between the two flanking surviving arc sites extends strictly past x=1; indeed both flanking values, at heights 1 and 4, are at least 4. Thus the two replaced sites are strict interior and all others lie on the boundary. The difference group has full unit height scale, and horizontal row compression produces the spine of heights 0,…,H and the additional site (1,1). Its normalized area is a=H versus k=H+2. Both true interior sites occupy nonextremal distinct heights after compression. This family gives a leading-coefficient obstruction for a real chord direction even when the number of boundary sites is unbounded. It does not contradict the conjecture.

## A direction with strict surplus exists when k≥52

For any lattice compression polygon, let h denote the number of lattice sites of Q missing from D and let s be the number of lattice sites strictly inside Q. Pick gives
$$
 a=k+h+s-2 .
$$
Assume first that three B-sites are collinear, and use their line direction. Set c=max x on Q. Then c≥2, and d≥2 since original B contains an interior lattice site at a strictly intermediate integer height. Suppose a≤k. Then s≤2. Inside Q is the triangle with vertices (0,0),(0,d),(c,t), where t is an integer between 0 and d. The open slice of this triangle at x=1 has length d(1−1/c)≥d/2; it contains at least ⌈d/2⌉−1 interior lattice sites, so d≤6. If 0<t<d, its open horizontal slice at y=t has length c. If t=0 use y=1, and if t=d use y=d−1. In both endpoint cases the open slice has length c(1−1/d)≥c/2. Thus s≥⌈c/2⌉−1 and c≤6. Then the bounding rectangle contains at most 49 lattice points, impossible for k≥52. Every direction with a collinear triple therefore gives strict surplus in this range.

If no three sites are collinear, all k−2 boundary sites are strict vertices. Choose **any** two nonparallel chord directions and take their primitive integer height functionals in the original lattice. The combined map is nonsingular over ℝ and integral on the lattice. It preserves convex position. If both height spans were ≤k, the transformed lattice polygon would lie in a rectangle of widths ≤k. Its perimeter in the ℓ¹ norm is twice the sum of the two widths, hence at most 4k (the positively and negatively directed increments in each coordinate telescope along the two boundary chains). The oriented directions of its k−2 consecutive edges are all distinct; each edge is at least as long as the primitive lattice vector in its direction. There are 48 oriented primitive vectors of ℓ¹ norm at most 6, with total norm 196. This follows from the shell counts 4,4,8,8,16,8 for norms 1,…,6. Therefore the perimeter is at least 7(k−2)−(7·48−196)=7k−154, which exceeds 4k for k≥52. At least one of the two chords has d>k and hence a≥d>k. This proves the claim.

These conclusions concern what the projection retains. For the original conjecture, eventual positivity for a fixed nonsaturated B also follows directly from uncompressed sumset growth. The directional theorem above shows that the *joint fiber data themselves* recover a strict leading surplus in this cardinality range. The all-companion case still requires finite-size inequalities or further incidence constraints. The cutoff 52 is sufficient.

## Reproduction

From the repository root run `python3 -I checks/planar-triangulation/two_interior_fibers.py`. The standard-library checker verifies the primitive-vector counts, a range of exact family hulls, distinct interior sites, compressed areas, exact growth of the explicit output data, and eventual failure at selected parameters. The mathematical proof covers all family sizes and all integer scales. [Reproducible checker](../../checks/planar-triangulation/two_interior_fibers.py)
