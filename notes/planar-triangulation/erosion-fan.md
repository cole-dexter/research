# A computable threshold for lattice polygon erosion

Cole Dexter and GPT 6.2 Astra. Technical note.

Let a full-dimensional lattice polygon P contain a lattice translate of a full-dimensional lattice polygon Q. Coordinates in a lattice basis identify the lattice with the integer plane. Let n,m be their lattice-point counts, T,t their doubled areas, and b_P,b their lattice boundary counts. Write e for the number of lattice translations z with Q+z contained in P. The [two-curve interpolation bound](cross-sections.md) reduces the saturated triangulation inequality, for distinct polygons up to translation with such containment, to the following sufficient inequality. Identical polygons up to translation satisfy the triangulation inequality by unimodular triangulation.

    n+m−3−e ≥ √(Tt).                                                (1)

The theorem below gives a uniform test for every P once Q is fixed, an explicit finite search for all residual P, and an unconditional answer for a family of Q. It leaves general Q unresolved. All arguments concern the erosion inequality itself.

## The threshold

Choose a complete smooth fan refining the outer normal fan of Q. This means a counterclockwise cyclic list of primitive integral vectors u_j, containing all the original primitive facet normals, with det(u_j,u_{j+1})=1. Compute

    r = number of rays,
    V = Σ_j [2−det(u_{j−1},u_{j+1})] = 12−r,
    G = b²−tV ≥ 0.

For K the convex hull of the lattice translation vectors, put R=2 area(K), let M be the mixed area normalized by 2 area(Q+K)=t+2M+R, and set h=n−#((Q+K)∩ℤ²).

* If h=0, (1) holds with surplus at least b−2.
* If h≥1, (1) holds whenever M≥G/[4(b−2)]. More sharply it holds whenever

      (b−4+2h)M + (b−2+h)² + t(b+b_P−4) ≥ G/4.                    (2)

* If the fan can be chosen with r≤4b+8, (1) holds for every P. In particular, every smooth lattice polygon Q has this property, since its unreﬁned fan has at most b rays. Every sufficiently large integer dilate of a fixed lattice polygon qualifies, even though P may have unrelated normals.

All statements allow K to be a segment or a point. A common lattice translate of Q is the only containment assumption; equality P=Q is allowed.

## Pick and the mixed-area matrix

For a segment of lattice length l put b_K=2l. For a point put b_K=0. These conventions preserve both Pick's counting formula and boundary additivity when K is added to a full-dimensional lattice polygon. For the latter, align the two normal fans and add lengths of parallel exposed faces in lattice units. Every lattice site in K translates Q into P by convexity. Consequently e=#(K∩ℤ²). The polygon Q+K is contained in P. Put H=M²−tR≥0 by Minkowski's inequality (or trivially for degenerate K). Three applications of Pick give

    L := n+m−3−e = t+M+b−2+h,
    T = t+2M+R+2h+b+b_K−b_P,
    L²−tT = H+(b−2+h)²+2M(b−2+h)+t(b+b_P−4−b_K).                (3)

The first equality gives L>0. If h=0, every vertex of P belongs to Q+K, so P=Q+K. Then (t+M)²−tT=H≥0, giving the first assertion. In particular, for P=aF, Q=b'F, where a,b' are positive integers with a≥b', the exact surplus in (1) is the lattice boundary count of Q minus two. The same holds after independent integral translations. The identical unimodular triangle has surplus one.

## Bounding the lattice boundary of K

Interpolate the value 1 at the rays u_j by a homogeneous function linear on each cone. Call it f. A primitive integral vector w in a cone has nonnegative integer coordinates α,β in that cone's unimodular basis. Thus f(w)=α+β≥1. For an arbitrary polygon K with lattice edge lengths l_w and outward primitive normals w,

    M(K,f) = Σ_w l_w f(w) ≥ b_K,              M(Q,f)=b.            (4)

For a segment use the two opposing normals with length equal to the lattice length; the formula follows by degeneration, or directly from the width formula for mixed area. A point makes both sides zero.

Here f is a virtual support function. The following verifies the mixed-area assertions without requiring a convex body with support function f. A cyclic list of support numbers v_j in a smooth fan has signed edge lengths

    l_j(v) = v_{j−1}+v_{j+1}−a_j v_j,     a_j=det(u_{j−1},u_{j+1}).

Indeed u_{j−1}+u_{j+1}=a_j u_j. Subtract the intersections of the two successive support lines on either side of u_j to obtain the formula. The bilinear pairing M(w,v)=Σ_j w_j l_j(v) is symmetric. For convex support functions it is the ordinary mixed area by polarization of doubled area (base times height). For arbitrary support lists it extends bilinearly: a sufficiently large multiple of a strictly convex support list added to any given list has strictly positive edge lengths. A strictly convex list on any given fan can be obtained from the tangent lines to a circle at its unit outer normals. Subdivision leaves the pairing unchanged because convex polygons do not change and every support list is a difference of two convex supports. We may therefore compute on a further smooth common refinement with K whenever needed. In particular M(f,f)=V by the displayed edge-length formula on the initially chosen fan. Its closed form 12−r also follows elementarily: inserting u+v between consecutive smooth rays u,v decreases V by one (the two neighboring a_j increase by one and the new a_j equals one); the three-ray standard simplex has V=9. Any two complete smooth fans admit a common refinement by these insertions. To see this, insert the target rays into a smooth cone using Euclidean subtraction of their coprime coefficients. Any smooth subdivision of a smooth cone is also obtainable by insertions: a nontrivial subdivision contains the ray with coordinates (1,1), as consecutive positive primitive rays straddling that slope have determinant at least two unless they are the original basis rays. Now induct on each subcone.

The pairing has at most one positive direction. Indeed, about a strictly convex list D, Minkowski's inequality for D and D+εu, valid for every list u and small ε, gives M(D,u)²≥M(D,D)M(u,u). Thus the orthogonal complement of D is negative semidefinite. Since the class of Q has square t>0, its own orthogonal complement is also negative semidefinite, by linear algebra. In that complement the square of K−(M/t)Q is −H/t and that of f−(b/t)Q is −G/t. Cauchy–Schwarz for the negative semidefinite pairing, followed by (4), gives

    t b_K ≤ b M + √(G H).                                          (5)

This reasoning does not require Q to be strictly convex on a refined fan. It proves G≥0 as well. The only convex-geometric input here is the planar mixed-area inequality; see R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, second edition, Chapters 5 and 7. [Publisher](https://doi.org/10.1017/CBO9781139003858)

By (3) and (5), use H−√(GH)≥−G/4 to obtain (2). When h≥1, b−4+2h≥b−2>0, giving the M threshold. To prove the fan-size test, b_P≥3 gives 4t(b+b_P−4)≥4t(b−1)≥t(r−12) and 4(b−2+h)²≥4(b−1)²≥b². These already cover G.

## An explicit finite area and coordinate bound

A strict failure requires h≥1, G>0, and

    M < M₀ := G/[4(b−2)],                  h < √G/2.

Moreover R≤M²/t and (5) gives b_K≤(b+√G)M/t because H≤M². Substitution into (3) gives the conservative finite bound

    T ≤ t+2M₀+M₀²/t+√G+b+(b+√G)M₀/t.                            (6)

For rational arithmetic one may round √G up. After a lattice translation arrange that P contains the fixed Q with 0 a vertex of Q. Choose independent vertices v,w of Q. For any vertex x of P, the triangles (0,v,x) and (0,w,x) belong to P, so |det(v,x)|, |det(w,x)|≤T. The two determinant coordinates bound both integer coordinates of x by inverting their 2×2 matrix. Thus the residual search for this particular Q has a finite, explicitly computable box. It can be quite large.

## Equal widths

Suppose $P$ contains a lattice translate of $Q$ and their widths in one fixed direction are equal. If $K$ is a point the conclusion follows directly from (3). Otherwise every allowed translation has the same coordinate in the given direction, so $K$ is a segment of lattice length $l$. The two supporting lines of $Q+K$ perpendicular to the chosen direction are also supporting lines of $P$. Each exposed face of $Q+K$ on these two lines contains a translate of $K$. Thus $P$ has two parallel edges of lattice length at least $l$, and each chain joining them around its boundary has lattice length at least one. Consequently $b_P\ge 2l+2=b_K+2$. Every term of (3) is then nonnegative. Hence the saturated triangulation inequality holds for such pairs at any size, even when the normal fans are singular. Equal polygons up to translation are covered by the usual integer decomposition property.

## A cutoff independent of the normal fan

Let d_j be the determinant of the consecutive primitive normals at the jth original vertex of Q. A cone of determinant d splits into at most d smooth cones. Indeed choose a primitive ray c with det(u,c)=1 and adjust c by an integral multiple of u so det(c,v) lies in {1,…,d−1}; this is possible by Bézout because the residue is nonzero when v is primitive and d>1. Recurse on the remaining cone. Consequently one can achieve r≤Σ_j d_j. The doubled area of the triangle on a vertex of Q and its two neighbors is d_j times the two incident lattice edge lengths, hence at least d_j. For four or more vertices, the interiors of the triangles at nonadjacent vertices are disjoint (the chord through the two neighbors separates them). Away from their boundaries a point belongs to at most two such triangles, so their doubled areas sum to at most 2t. For a triangle the sum is 3t. In every case r≤3t.

Pick gives b≤t+2. Now G=b²+t(r−12)≤4(t−1)². The case t=1 gives G=0 and allows no failure. For t≥2 a failure would require M<(t−1)², h<t−1, R≤M²/t and b_K≤(b+√G)M/t≤3M. Since b_P≥3, the second identity in (3) gives

    T < (t−1)⁴/t + 5(t−1)² + t+2(t−1)+(t+2)−3
      = t³+t²−2+1/t.

In particular (1) holds for all nested P,Q with T≥t³+t², uniformly in both lattice polygons. The stronger bound r≤2t can be used when Q has at least four vertices.

## How much can a different majorant help?

Choose the minimal smooth subdivision in each original normal cone, obtained from any smooth subdivision by removing internal rays with a_j=1. On all retained internal rays one has a_j≥2: positivity follows because the three consecutive rays lie in a strongly convex original cone. Any fan-linear majorant on that same fan that still takes the value 1 on all original facet normals and bounds 1 on every primitive normal has the form f+d, with d=0 on the old rays and d_j≥0 on the internal rays. It satisfies M(Q,d)=0, hence M(d,d)≤0. Also M(f,d)=Σ_j d_j(2−a_j)≤0. Therefore (f+d)²≤V. In this fixed-fan, fixed-boundary-value class, varying the support marks cannot decrease G. A majorant can instead be adapted to the actual normals of K, or larger values can be allowed on the original facet normals, changing both sides of (5).

## An exact nonsummand example

Take Q with vertices (0,0),(1,0),(2,31) and P with vertices (0,0),(7,1),(13,218). Both have exactly three boundary lattice points. They have respectively 18 and 759 lattice points and doubled areas 31 and 1513. The eroded hull K has 527 lattice points, doubled area 1007 and 45 boundary lattice points. The mixed area is 202 and h=13. The computed fan has 37 rays, V=−25 and G=784. Thus M>196=G/[4(b−2)] proves (1), even though the r≤4b+8 test does not apply. Directly, 247²−31·1513=14106. The nonzero erosion size and equality of the boundary counts rule out P being Q plus a positive-dimensional lattice summand.

[Exact standard-library checker](../../checks/planar-triangulation/check_erosion_fan.py). From the repository root run `python3 checks/planar-triangulation/check_erosion_fan.py`. It independently enumerates lattice translations by testing the three vertices of Q, forms their convex hull, and checks (3), (5), the fan and the stated squared surplus.
