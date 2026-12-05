# Transport through occupied convex layers

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let A and B be finite noncollinear sets in the real plane. Repeatedly replace each set by the sites strictly inside its convex hull. If each input reaches a **nonempty point or collinear set** in this process, then
$$
             \sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)} .
$$
In particular the conjecture holds for any two centrally symmetric finite planar configurations that contain their respective centers. The configurations can omit arbitrary pairs of sites while retaining that symmetry and their centers. The hypotheses concern the two inputs separately. Their centers, layer shapes and numbers of layers can differ. [Original planar conjecture](https://doi.org/10.1007/s00454-019-00131-9)

More generally, for any two nonempty layers reached after i and j deletions, put X(S,U)=[τ(S+U)−τ(S)−τ(U)]/2. The triangle count of a nonempty segment support or point is defined to be zero. Then
$$
 X(A,B)\ \ge\ X(A_i,B_j)+\sqrt{[\tau(A)-\tau(A_i)][\tau(B)-\tau(B_j)]}.       \tag{1}
$$
If the remaining fractions τ(Aᵢ)/τ(A) and τ(Bⱼ)/τ(B) agree, a verified triangulation bound for that inner pair implies the original bound for A and B. Formula (1) permits nonconvex occupied sets and applies whether or not the innermost layer is collinear. It gives the conjectured mixed term directly when both residual triangle counts are zero.

## The cost of removing one layer

For a nonempty finite set S, assign the perimeter count b(S) to be its number of occupied boundary points in the planar case and 2(|S|−1) in dimension zero or one. Thus τ(S)=2|S|−b(S)−2 in all three cases. One has b(S+U)≥b(S)+b(U). For two planar inputs this follows by summing along their exposed edges. In each edge direction the endpoint-to-endpoint contribution from ordered addition is at least the sum of the contributions of the two exposed faces. [Occupied boundary identity](edge-excess.md)

For a planar input and a segment of k sites, the two exposed faces whose normals are perpendicular to the segment gain at least k−1 sites each by one-dimensional addition. Every other directed edge of the planar hull retains its occupied count. Equivalently, subtract one at each directed edge before adding so vertices are counted once. Adding a point translates the set. Parallel segments satisfy the boundary inequality by one-dimensional addition. Transverse segments give a grid in a parallelogram with b(S+U)=2(|S|−1)+2(|U|−1).

Suppose S is planar and its next layer S′ is nonempty. Write C=S+U and C′=S′+U. Every site of C′ lies strictly inside the convex hull of C. Set d=I(C)−|C′|≥0 and E(S,U)=b(C)−b(S)−b(U)≥0, where I counts the occupied strict interiors in the plane. From τ(S)−τ(S′)=b(S)+b(S′) one obtains the exact identity
$$
 X(S,U)-X(S',U)=b(U)+d+\tfrac12[E(S,U)+E(S',U)] .                 \tag{2}
$$
Indeed τ(C)−τ(C′)=b(C)+b(C′)+2d. These formulas continue to hold when S′, U, or C′ is degenerate, using the stated perimeter convention. The analogous one-layer bound in U follows by symmetry.

## Matching the areas between integer layers

Let a(x) be the piecewise linear function joining b(A₀),…,b(Aᵢ) at consecutive integers, and let b(y) interpolate b(B₀),…,b(Bⱼ). The sum of consecutive boundary counts equals the decrease in τ at each step. Hence
$$
 2\int_0^i a(x)\,dx=\tau(A)-\tau(A_i)=P,\qquad
 2\int_0^j b(y)\,dy=\tau(B)-\tau(B_j)=Q.
$$
Interpolate the actual numbers X(Aᵣ,Bₛ) bilinearly on each unit square to obtain a continuous function V(x,y). Equation (2) along the horizontal and vertical edges gives throughout each open square
$$
                    -\partial_x V\ge b(y),\qquad -\partial_y V\ge a(x).
$$
For example, the negative x-derivative is the linear interpolation of the two horizontal edge decreases. Each is at least the corresponding boundary count of B. For i=0 or j=0, (1) follows from the one-sided decrease, so suppose both are positive.

Choose the increasing curve y(x) by matching cumulative integrals,
$$
     \frac{2}{P}\int_0^x a(u)\,du=\frac{2}{Q}\int_0^{y(x)}b(v)\,dv .
$$
The profiles are positive except possibly at a terminal singleton. Thus on the open intervals between the finitely many crossings of grid lines, y′(x)=Qa(x)/(Pb(y(x))). The chain rule and the arithmetic–geometric mean inequality give
$$
   -\frac{d}{dx}V(x,y(x))
       \ge b(y(x))+a(x)y'(x)
       \ge 2\sqrt{a(x)b(y(x))y'(x)}
       =2\sqrt{Q/P}\,a(x).
$$
Integrate on those intervals and add. If an endpoint profile vanishes, first integrate to an interior point and then use continuity of V, of the cumulative integrals, and of their inverses. The right side integrates to √(PQ), giving (1).

For the matched-fraction assertion, an inner mixed gain of at least √(τ(Aᵢ)τ(Bⱼ)) plus √(PQ) is exactly √(τ(A)τ(B)) at equal remaining fractions. In the degenerate-core case the terminal mixed gain is nonnegative since the input triangle counts are zero and the output triangle count is nonnegative. For the symmetry corollary, central symmetry persists under each deletion. As long as a symmetric set is planar its center is a strict interior point, and therefore remains occupied in the next layer. In finitely many steps the remaining set containing the center has dimension at most one.

## A necessary condition for equality

When both integration intervals have positive length, put r=√(Q/P). In the arithmetic–geometric mean step the exact slack is [b(y)−r a(x)]²/b(y). Equality in (1) therefore requires b(y(x))=r a(x) everywhere in the interiors of those intervals, by continuity. Then y′=r on each smooth piece, so j=ri and b(rx)=r a(x) throughout. In the case of two degenerate cores this implies τ(B)/τ(A)=(j/i)² for equality in the original conjecture. The terminal pair must also have zero mixed gain. In particular two nontrivial terminal segments in different directions force strict inequality.

## A sufficient terminal comparison

A planar layer with every site on its boundary has positive triangle count even though its successor is empty. The integral above stops at its last nonempty layer. For a possible continuation, consider one such layer H and a planar layer S whose occupied strict interior S′ is nonempty. Set v₀=X(H,S), v₁=X(H,S′) and N=|S′|. In a partially traversed layer, the residual area polynomial is
$$
  (1-f)^2\tau(S)+2f(1-f)(2N-2)+f^2\tau(S'),\qquad 0\le f\le1 .
$$
This follows by integrating the linear segment between b(S) and b(S′), and works for a collinear S′ as well. If [(1−f)v₀+fv₁]² is at least τ(H) times this polynomial at every possible hollow terminal contact, the same bilinear argument can stop at the first terminal while the fractions of residual area are equal. This is a sufficient condition for extending the proof. The classical square-root bounds at f=0,1 alone do not establish the interpolated inequality. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

[Exact layer recurrences, integer path lower bounds and physical examples](../../checks/planar-triangulation/convex_layer_transport.py)
