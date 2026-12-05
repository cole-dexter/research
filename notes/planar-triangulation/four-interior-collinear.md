# Four collinear occupied interior points

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let H consist of the four occupied strict interior sites of a finite planar summand B and assume that H is collinear. Then the triangulation inequality holds for every noncollinear finite real companion A. The saturated part has a stronger directional estimate on arbitrary skipped lattice levels. The nonsaturated proof below uses previously established growth and cutoff estimates and a short finite computation.

## A saturated summand and skipped height levels

By [shared-difference rigidity](shared-difference-rigidity.md), a failure has equal difference groups. The [rank-three pair theorem](rank-three-pair.md) excludes common rank at least three. Noncollinearity gives rank at least two, so after separate translations the inputs lie in the same physical rank-two lattice. When B fills its lattice polygon, its four interior sites are consecutive in a primitive lattice direction. Choose unimodular coordinates that make them horizontal at height zero. The segment from (0,0) to (1,0) is strictly interior after translation. If a hull vertex (u,v) has v≥2, interpolate it with that segment with vertex weight 1/v. The strictly interior interval at height one has abscissae [u/v,(u+v−1)/v] and contains an integer. Reflection deals with v≤−2. Both extreme rows exist. Translate to put B on heights 0,1,2 and take A on arbitrary occupied integer heights y₀<⋯<y_s. We can assume s≥2 since A has interior points. Set d_j=y_(j+1)−y_j.

We prove the stronger row-count inequality
$$
 \tau(A+B)\ge (1+s/2)\tau(B)+(1+2/s)\tau(A).
$$
Use the path averaging of [the three-line envelope](three-line-envelope.md) and [the general path estimate](../arxiv-1812.04117.md), indexing vertices (i,j) by the B-row and A-row. At each selected nonextreme height k=i+y_j, for the left side write a_i and b_j for the leftmost occupied abscissae of the two rows, and use their negatives at right endpoints for the other side. For either side let δ denote the indicator that the physical hull endpoint of the slice is absent (zero on extreme rows). Let L(i,j) count the distinct endpoint sums strictly below a_i+b_j at its actual height k. Relative to the path's baseline row-width contribution and its two input mark counts, the one-sided surplus at (i,j) is at least
$$
 G(i,j)=2L(i,j)+δ_C(k)-δ_B(i)-δ_A(j).
$$
This follows by counting the distinct points strictly outside the interval of the chosen row sum at each end. Extreme path endpoints have zero marks. Every G≥−1; a negative G requires both input marks and the output mark and no cheaper endpoint at that height. In particular only B-row i=1 can have losses. The general row-width path decomposition and the expected visit counts apply to arbitrary increasing heights because an individual path selects distinct increasing physical heights. Every unselected intermediate height supplies its whole contribution to τ(C), namely 2(|C_k|−1)+δ_left(C_k)+δ_right(C_k).

Use the existing 4s equally weighted paths: B moves at a,a+s (0≤a<s), A moves at 2j+b (b=0,1), with a common fair tie order. The multiplicity of visits to (1,j) is λ_(j−1)+λ_j, with λ_−1=λ_s=0 and
$$
 λ_j=4\min(j+1,s-j)-\mathbf1_{2j=s-1}.
$$
Consequently it suffices to cover each adjacent pair λ_j[G(1,j)+G(1,j+1)] on both sides, using the spare rows described below once per gap.

For d_j=1 the two adjacent gains for each side sum to ≥0 exactly as in the consecutive-height theorem. For detail, on a marked B side the occupied middle endpoint lies strictly toward the interior from the chord joining the two extreme endpoints. Normalize the extreme abscissae to zero by an affine shear, and write the occupied middle endpoint as t>0. If G(1,j)=−1, the competitor (0,j+1) at the same physical height gives b_(j+1)≥t+b_j. At the next height (2,j) is strictly cheaper than (1,j+1). If the next output side is occupied and the next A side is deficient, the occupied physical minimum is at most the hull endpoint of A at y_j, which is strictly below b_j because δ_A(j)=1. This gives two distinct cheaper endpoint sums: b_j and the attained physical minimum. In all cases G(1,j+1)≥1. Reversing the adjacent pair handles a negative G(1,j+1).

Suppose d_j≥2. Whenever the path performs this A-step at B-state 1, it selects no height strictly between y_j+1 and y_(j+1)+1. In particular it omits BOTH y_j+2 and y_(j+1); these coincide exactly at d_j=2. The interiors of these height intervals are disjoint for distinct j. The count of paths crossing the jth A-step at B-state 1 is
$$
 E_j=8\min(j,s-1-j)+4-2\mathbf1_{2j=s-1}\ \ge\ λ_j\quad(s\ge2).
$$
Indeed use B-first tie bit c=0 and B-second c=1; sum the indicator a+c≤2j+b<a+s+c over a,b,c. For 2j<s−1, the upper inequality never excludes an eligible a, and the four partial counts sum to 8j+4; in the odd midpoint two extreme choices are lost from this expression. Reflection handles the other half. Thus each of the ≥λ_j crossing paths can use the actual bridge-row mass to pay both endpoint costs for that gap.

- If B has no marked middle side, there is nothing to pay. If it has both sides marked, both physical middle endpoints are interpolations between the respective extreme endpoints (an interior-height polygon vertex would belong to B). The middle section contains four strictly interior lattice points. Its length is strictly greater than three. The sum of the lengths of the extreme integer intervals is twice this length, hence at least one extreme has length ≥4. That extreme belongs to B in full. Its sum with the corresponding A-row lies on one of the bridge heights and contains at least five sites. This one omitted row contributes at least eight units, enough for the four possible unit losses.
- Suppose B has one marked side. At d_j>2 the two bridges are distinct. A negative G at j implies the A-row is marked on that side, so its sum with the top B-row at y_j+2 contributes at least one unit: either the physical row extends past this sum on that side, or its endpoint remains marked. Apply the same observation at j+1 using the bottom row.
- At d_j=2 there is a single bridge. If it contains two or more points it contributes ≥2, enough. If it contains just one point x, both A-rows and both B extreme rows must be singletons, with A_j+B_2=A_(j+1)+B_0={x}. If either G is negative, the corresponding A mark puts x strictly inside the sum hull on the marked side. It is strictly inside the opposite side as well: the physical middle slice of B extends strictly past the midpoint of its two extreme singletons towards this opposite side, by noncollinearity and the marked side's chord description. Add the midpoint of the two A singletons, at height y_j+1. The sum of the two midpoints is x. The singleton bridge therefore has two missing endpoints and contributes two.

Each possible negative gain has now been paid in the path average without using another gap's bridge. The claimed directional bound and hence the square-root bound follow.

## Nonsaturation

Let n=|A|, i=I(A), t=τ(B)=|B|+2, b=t−6. Prior theorems allow i≥4 and 9≤t≤242 (the boundary theorem applies at b≥79·3=237). The nonsaturated cutoff gives n≤6(t+1)−1=:nmax for a failure. Put x=|A+B|−n, y=I(A+B)−i. Each is ≥t−3; the original physical rows give |A+H|≥n+3R≥n+9 since at least three rows meet A. Hence n≤i+y−9. Edge growth yields x−y≥t−6. The general envelope F(g)=1+g(g−t)/(2t) gives n≤F(x)+3/2 and i≤F(y)+3/2. If x≥y+t, then n+i≤2i+y−9≤F(y+t)+F(y), proving the sign via 4t[F(y+t)+F(y)−2]=4y². Thus it suffices to consider x=y+t−h, 1≤h≤6.

The Laurent-layer recurrence has mass u≥1, tail budget ≥u, and charge at least c(u)=min(L,t−5+u), with L=min(2t−9,max(t+1,2t−20)) for nonsaturated B; this uses both D≥t+1 and Scott's bound as in the three-interior note. For t=9 improve this to c(u)=4+u when u≤5, c(6)=9, c(u)=10 for u≥7: if charge ≤9<D, the prior generic-pencil bound gives u≤(9−4)+(9−8)=6. Consequently n≤Q(x), i≤Q(y), where
$$
 Q(g)=\max\big(\{0\}\cup\{u+Q(g-c(u)):u+c(u)\le g\}\big).
$$
Above the first capped mass only the largest feasible u=g−L need be considered (with L=10 in the improved t=9 profile).

A strict failure requires n+i≥v=floor((2y−h)²/(4t))+3. As n+i≤2nmax, this also gives y≤floor(sqrt(2tnmax))+3. Set N=min(nmax,Q(x)), J=min(nmax−3,Q(y)). All three conditions J≥4, N+J≥v, 2J+y−v≥9 are necessary, with the last from n+9≤i+y. The attached standard-library checker excludes their conjunction for all 445,320 budgets. This completes the nonsaturated case. Source inputs are the notes three-interior-summand.md, nonsaturated-uniform-cutoff.md, exceptional-triangle-counts.md, sparse-interiors.md, and shared-difference-rigidity.md. No geometry of the real input A is inferred from a nonfaithful lattice projection.

[Exact checker for the finite cutoffs and path multiplicities](../../checks/planar-triangulation/four_interior_collinear.py)
