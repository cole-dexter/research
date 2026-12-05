# A saturated parallelogram and an arbitrary sparse homothetic hull

Cole Dexter and GPT 6.2 Astra. research note, 2 December 2026.

Let Q be a two-dimensional parallelogram with its four vertices in a planar lattice Λ. Write B=Q∩Λ. For any real λ>0, let A be any finite set with conv(A) a translate of λQ. Write τ(X)=2I(X)+b(X)−2, where I and b count the occupied interior and boundary sites of the planar set. Then
$$
 \sqrt{\tau(A+B)} \ge \sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
We first prove a stronger rectangular statement. In coordinates given by the sides of Q, the input hull can be [0,h]×[0,k] for any positive integers h,k, with arbitrary A in the lattice. A finite iteration gives every lattice-compatible scale. The shared-difference theorem extends the conclusion to arbitrary real A with the same prescribed hull. Neither the number nor the arrangement of omitted sites in the dilate enters the proof. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. The case of an affine Cartesian grid as summand has a prior grid argument. Edge directions of the lattice parallelogram here need not give a lattice basis.

## Corner grid and weights

Translate the two inputs separately and use the full side vectors of Q as a real coordinate basis. Thus Q=[0,1]² and Z²⊂Λ with index d. For this part take P=conv(A)=[0,h]×[0,k] with h,k positive integers and A⊂Λ. Every site has a fractional part θ∈Λ/Z² in the half-open unit square. On an axis of length l the coordinates in a coset are indexed by j=0,…,l if the fractional part in that coordinate is zero, and by j=0,…,l−1 otherwise. In the former case the two extreme indices each have weight 1/2 and the remaining ones weight 1; in the latter all indices have weight 1. Use the product of the two weights. Let aθ and wθ be the weighted sums of occupied sites for A and C=A+B, using the input rectangle and its (h+1)×(k+1) enlargement respectively. The four hull corners occur in both sets. All interior sites weigh one, edge-interior sites weigh one half and each of four corners weighs one quarter. Consequently
$$
 \sum_θ a_θ=\tau(A)/2,\qquad \sum_θ w_θ=\tau(C)/2,\qquad\tau(B)/2=d.
$$
The last equality follows because at scale one the coordinate weights in each coset sum to one in each direction and all sites are occupied. The maximum possible aθ is hk in every coset.

Put G=max aθ>0. For every θ we have wθ≥G. In fact, for any γ fix any b∈B in coset θ−γ and translate all A-sites of coset γ by b. A coordinate that was fractional and becomes integral has a carry of one, so every image coordinate is strictly between the two output endpoints. A coordinate that stays integral is shifted by zero or one and its weight cannot decrease. Fractional target coordinates have unit weight. This injective translation proves wθ≥aγ, as claimed.

## Local inequality

For each θ we prove
$$
 a_θ<hk\quad\Longrightarrow\quad w_θ\ge a_θ+1+2\sqrt{a_θ+1}.
 \tag{1}
$$
If aθ=hk, translating by the four corners of B fills the entire output grid of that coset and wθ=(h+1)(k+1).

Fix the coset. For an integral coordinate index j use its centered unit interval clipped to its input axis [0,l]. For a fractional index j use [j,j+1]. These intervals tile [0,l] up to endpoints in either case; also use the corresponding tiling of [0,l+1] at output. The rectangle union U of the occupied input cells has area a=aθ; the output cell union has area w=wθ. The expansion W=U+[0,1]² is precisely the cell union of the translated index set X+{0,1}². This follows one coordinate at a time, since even an input endpoint half-cell enlarged by [0,1] is exactly the union of its two clipped output cells. In particular W is contained in the output union.

The output also contains all four *extreme index corners* of its grid. Indeed the input has physical corners with index pairs in {0,h}×{0,k}; adding to these sites of B of fractional part θ permits 0 or 1 in each integral coordinate of B and its unique fractional value in each fractional coordinate. This supplies both extreme indices in each coordinate independently.

First suppose a>0 and call r and s the lengths of the two coordinate projections of U. Then a≤rs. Expanding horizontally by the unit segment adds at least s area by integration along the nonempty horizontal sections. A subsequent vertical expansion adds at least the length of the already-expanded horizontal projection, which is at least r+1. Hence |W|≥a+r+s+1. If either coordinate projection has a gap, it has a gap of length at least one: every omitted cell separating occupied intervals is a full unit interval. Expanding along that coordinate first increases its projected length by at least two. The same argument gives |W|≥a+r+s+2. In the zero coset r,s≥1 since A contains both extreme half intervals. In each other coset at least one axis uses full cells, so r+s≥3/2. Thus
$$
 (r+s+1)^2-4(rs+1)=(r-s)^2+2(r+s)-3\ge0.
$$
This proves (1) when a projected gap occurs.

Next suppose both projections are intervals and one has a proper index range. This cannot occur in the zero coset, since A occupies the four physical corners there. For another coset a missing extreme input index leaves at least two extreme output corners outside W, comprising the ends of the corresponding side of the output box. They are distinct, since h,k≥1. Both must appear in the output, and each weighs at least one half (there is at least one fractional coordinate). Hence w≥|W|+1, giving (1) by the same inequality.

It remains to treat two complete index projections. Now r=h,s=k. If a≤hk−1 the original area estimate gives w−a−1≥h+k≥2√(hk)≥2√(a+1). Otherwise exactly one half-weight site is missing. Indeed only the zero coset has quarter-weight sites, and those four sites are occupied. In a product of two consecutive index intervals a binary corner expansion can miss an output site after deleting a single input site only if that output site had a single predecessor. When each input axis contains at least two indices, such sites are extreme output corners and have already been supplied. The remaining case with a single input index along an axis requires length one on a fractional axis; a full projection on the other axis then forces all sites to be present. Thus w=(h+1)(k+1) in the half-deficit case. Here w−a−1=h+k+1/2≥2√(hk+1/2), since (h−k)²+h+k+1/4−2≥0.

Finally an empty input coset is necessarily nonzero. If both coordinates are fractional, its four mandatory output corners have total area four. If just one coordinate is fractional, the two fractional extreme indices pair independently with the union of integral indices {0,1,l,l+1} along the integral axis of length l, whose distinct members have total weight at least two. This gives w≥4 and proves (1).

## Combining the cosets

Write T=√G and a=aθ. If a<hk and G−a≤2T, then
$$
 4(a+1)-(T+a/T)^2=4-(G-a)^2/G\ge0.
$$
Inequality (1) therefore gives wθ−a−1≥T+a/T. If G−a≥2T, the cross-coset estimate gives wθ−a−1≥G−a−1≥T+a/T, since (G−a)(1+1/T)≥2T+2. For a full input coset T=√(hk) and wθ−a−1=h+k≥2√(hk)=T+a/T. Summing proves the stronger inequality
$$
 \sum_θ w_θ\ge \sum_θ a_θ+d+dT+\frac{\sum_θ a_θ}{T}.
$$
The last two terms are at least 2√(dΣaθ), proving the result. Equality in the final AM–GM requires every input coset to have mass G. If G<hk, then (1) gives *strictly* more than 2√G for each gain wθ−aθ−1. Thus equality in this rectangular comparison requires every coset to be full and h=k. Conversely these conditions give equality. In particular any deletion from a homothetic lattice dilate, with its hull vertices retained, makes the inequality strict. For example, if both side vectors of Q are primitive in Λ, every lattice parallelogram with its sides parallel to those of Q has positive integer side lengths h,k in these coordinates. The stronger rectangular theorem applies directly, without homothety. The same disconnectedness argument below handles a real input outside the lattice.

## All scales, including arbitrary real inputs

Suppose first that A⊂Λ after aligning a corresponding corner to the origin. A side vector v of Q and λv are both nonzero lattice vectors, so λ=p/q is rational, in lowest terms. Choose integers a,b with aq+bp=1. Then v/q=av+b(pv/q) lies in Λ for each of the two side vectors. Consequently Q=qQ′ and P=pQ′ for a lattice parallelogram Q′. Write B′=Q′∩Λ. We have B=qB′ (a q-fold Minkowski sum). For an explicit verification use the side vectors of Q′ as a basis: an element of qQ′ in coset θ has an index from 0,…,q in integral coordinates and 0,…,q−1 in fractional coordinates. Choose its summand in B′ with fractional part θ, index zero on fractional axes, and index one on an integral axis only when its target index is q. The remaining integer vector lies in [0,q−1]² and is a sum of q−1 corners. This proves the identity, including q=1.

Now apply the integer theorem successively to A+lB′ with the summand B′, for l=0,…,q−1; the input hull at step l is (p+l)Q′. Summation gives √τ(A+B)≥√τ(A)+q√τ(B′). Since B and B′ fill their hulls, Pick's theorem gives τ(B)=q²τ(B′). This proves the stated result in the lattice. If A omits any lattice site of its hull, the first integer comparison is strict. If it fills its hull, all intermediate sets are saturated by the same grid decomposition, and equality holds.

For arbitrary real A, translate a corresponding hull corner to zero. All B differences lie in Λ. If any point of A lies outside Λ, no shared-difference edge joins its Λ-coset to the coset of the origin. The one-disconnected-summand theorem in [the shared-difference theorem](shared-difference-rigidity.md) gives the inequality. Otherwise the rational-scale argument just given applies. In particular irrational scales cannot cause a failure.

## A sparse example beyond Cartesian grids

In the ordinary integer lattice take Q′ spanned by (1,0) and (3,7), and B=(2Q′)∩Z². Each direction along an edge of Q′ is primitive but the sides have determinant seven. Each edge of 2Q′ has three sites. A Cartesian-product set with those same two edge cardinalities would have nine sites, whereas B has 33. Thus B is not an affine Cartesian grid.

Take the four corners of 5Q′ and add each (x,y)∈5Q′∩Z² with x+2y≡0 or 1 (mod 5) and either y<7 or y>28. Direct sums give the following counts.

| Set | Occupied | Strict interior | τ |
|---|---:|---:|---:|
| A | 30 | 24 | 52 |
| Q′∩Z² | 10 | 6 | 14 |
| B | 33 | 25 | 56 |
| A+(Q′∩Z²) | 155 | 141 | 294 |
| A+B | 286 | 264 | 548 |

The hull 7Q′ contains 358 lattice sites, so even the final sum omits 72 sites. The weighted proof applies despite these omissions. The companion Python program reconstructs this example in its original coordinates and checks the two intermediate signs and the final sign by integers. It also enumerates 80,011 small local weighted-cell configurations and checks the joint estimate for 2,003 whole input pairs. The general results follow from the proof above. The program checks the local inequalities, boundary weights, strictness and bookkeeping in small cases.

## Sources and scope

The conjecture appears as Conjecture 1 in Böröczky, Matolcsi, Ruzsa, Santos and Serra, [primary paper](https://doi.org/10.1007/s00454-019-00131-9). The source note for the all-real reduction is [Shared differences and bounded affine models](shared-difference-rigidity.md). The present argument uses elementary segment expansions, finite cosets, and weighted counts. The proof first aligns the corners at each integer step, then uses all intermediate sumsets to cover rational scales. The nonhomothetic rectangular conclusion also applies whenever the input side lengths are positive integral multiples of the corresponding summand sides. From the repository root, run `python -B checks/planar-triangulation/check_parallelogram.py` with Python 3 and its standard library. [Exact regression checker](../../checks/planar-triangulation/check_parallelogram.py)
