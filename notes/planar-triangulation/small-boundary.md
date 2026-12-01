# Boundary summands of at most nine points

**Cole Dexter and GPT 6.2 Astra**

**Theorem.** Suppose $B$ consists of at most nine points, all on the boundary of its two-dimensional convex hull. Every noncollinear finite planar set $A$ satisfies
$$
\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)},
$$
where $\tau(X)=|X|+|X_{\mathrm{int}}|-2$ and $X_{\mathrm{int}}$ denotes the occupied interior of the convex hull. This is a partial result on Conjecture 1 of Böröczky, Matolcsi, Ruzsa, Santos and Serra. [Original conjecture](https://arxiv.org/abs/1812.04117)

Put $C=A+B$, $n=|A|$, $i=|A_{\mathrm{int}}|$, $b=n-i$, $m=|B|$, $s=m-1$ and $t=\tau(B)=s-1$. The original three-point theorem and the [row theorem for boundary sets of four points](../arxiv-1812.04117.md) cover m≤4. Thus take 4≤s≤8. When i=0 both summands are boundary sets and the original Theorem 8 applies.

First consider a B whose difference lattice has rank ≥3, or has rank two with at least one lattice point in the interior of its hull in the lattice it generates. The [hyperplane-section estimate](toric-sections.md) applies. Its positive-genus argument requires an interior lattice point in rank two, which may be absent from B. For k≥1 it gives
$$
 g_B(k)\ge u_s(k)=\left\lceil\frac{s+\sqrt{s^2+8s(k-1)}}2\right\rceil.
$$
Thus Δ=τ(C)−τ(A)≥u_s(n)+u_s(i) when i≥1: all points of A_int+B are strictly interior. We must show Δ≥t+2√(t(n+i−2)).

Another bound comes from replacing A with its entire occupied boundary A₀. This preserves its convex hull and that of the sum, so τ(C)≥τ(A₀+B). For b≥4 and m≥4, equation (21) in the proof of Theorem 8 of Böröczky et al. gives τ(A₀+B)≥2(τ(A₀)+τ(B)), more than the bare theorem statement. It follows that
$$
    Δ\ge n-3i+2s-4 \quad (b\ge4).
$$
The proof of (21) treats the case of similarly oriented triangles as well. [Original paper, §5](https://arxiv.org/pdf/1812.04117#page=19)

### All n when B has five points, without enumeration

Put a=√(8n−4), d=√(8i−4)≥2 and R=√(12(n+i−2))=√(3(a²+d²)/2−12). The first bound gives Δ≥4+a+d. If 1+a+d<R, then
$$ a²-4ad+d²>4a+4d+26. $$
Since a≥d, this implies a>3d. Consequently
$$ a²-3d²>4a+4d+26+4d(a-d)\ge12a-4d+26. $$
Moreover 12a−4d≥8√(3(a²+d²)/2), because its square comparison reduces to 3a²−6ad−5d²≥0 for a≥3d. Thus n−3i+1=(a²−3d²)/8>R. Also n>9i−4 and hence b≥4. The boundary estimate now gives Δ≥n−3i+4>3+R.

### Larger sizes, including small configurations

If i−1≥(n−1)/4, then
$$ (\sqrt{n-1}+\sqrt{i-1})²\ge(9/5)(n+i-2). $$
This follows by setting r=√((i−1)/(n−1))∈[1/2,1] and factoring 5(1+r)²−9(1+r²)=2(2r−1)(2−r). Since 18s/5≥4(s−1) for s≤10, the two growth estimates give Δ≥s+2√(t(n+i−2)). If i−1<(n−1)/4, then i<(n+3)/4. For n≥900, b≥4 and
$$
 n-3i+s-3>n/4+s-21/4\ge n/4-5/4>6\sqrt n
 \ge 2\sqrt{(s-1)(n+i-2)}.
$$
Use the boundary estimate again.

For 4≤n<900, the [Python verifier](../../checks/planar-triangulation/small_boundary.py) computes the integer ceilings in both estimates and compares the result to t+⌈2√(t(n+i−2))⌉. It checks all 2,009,280 parameter triples with 4≤s≤8 and 1≤i≤n−3. Exactly four require an additional interior point count:

|s|n|i|required Δ|u_s(n)|sufficient I(C)|
|---:|---:|---:|---:|---:|---:|
|8|20|1|31|22|10|
|8|22|1|32|23|10|
|8|36|3|40|28|15|
|8|42|4|43|30|17|

Let p be the number of vertices of the hull of B. For fixed a∈A₀, its normal cone on the unit circle is a closed arc of angular length <π, or one direction if a belongs to the relative interior of a hull edge. A vertex v of B has a+v on the boundary of C exactly when its normal cone intersects that arc. The number of such vertices is at most one plus the number of outward edge normals of B in the closed arc (the vertex cones partition the circle with overlaps at their endpoints). Sum over a. For each edge normal e of B, only the face F_A(e) contributes. Relative to the baseline one point per such face, all surpluses sum to at most the sum over A's edges of (number of occupied edge points minus one), which equals b. Therefore the number of incident pairs (a,v) is at most 2b+p. Some vertex v supplies at least n−1−⌊2b/p⌋ interior points through translation A+v. If p≥4 the four configurations have at least 10,11,19,22 such points respectively.

If p=3 and points other than triangle vertices occur on just one side, B lies on two parallel lines and the earlier two-row theorem applies. Otherwise take occupied points in the relative interiors of two distinct sides. A translated point a+v can be on the sum hull only if a belongs to the supporting face with the corresponding outward normal. Two such faces of A overlap in at most one point. One therefore contains at most ⌊(b+1)/2⌋ points, yielding I(C)≥n−⌊(b+1)/2⌋. This suffices in all four rows.

### Hollow polygons

Translate B into its own rank-two difference lattice. A two-dimensional lattice polygon with no interior lattice point has width one or is unimodularly equivalent to 2 times a unimodular triangle. This classification is recalled in [Blanco, Haase, Hofmann and Santos, p. 2](https://www.ams.org/btran/2021-08-14/S2330-0000-2021-00062-X/S2330-0000-2021-00062-X.pdf#page=2). In width one all vertices and sites lie on two parallel lattice lines, so the two-row result applies without size restrictions. The triangle 2Δ has precisely six lattice points, its vertices and side midpoints. For m=6 the six points form the sum of two copies of the unimodular triangle, covered by the remark after Theorem 7 of the original paper. For m=5 the hull vertices and two midpoints must all belong to B. Slice parallel to the side with the missing midpoint; the two included midpoints are exactly the endpoints of the only intermediate hull slice. The [row theorem](../arxiv-1812.04117.md) covers every A. Smaller m were already handled.

### Reproducing the finite inequalities

From the repository root run

```sh
python3 checks/planar-triangulation/small_boundary.py
```

The checker uses Python’s integer square root, checks the four rows listed above against the two geometric estimates, and reports the total number of triples. The proof for five sites uses only the symbolic argument. The repository’s [earlier closure results](../arxiv-1812.04117.md) and the [toric estimate](toric-sections.md) supply the two inputs for the larger cases.
