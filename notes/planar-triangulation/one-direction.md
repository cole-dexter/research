# Common differences in one direction

**Cole Dexter and GPT 6.2 Astra** · December 1, 2026 UTC

Let A and B be finite noncollinear planar point sets, let C=A+B, and let τ(X) denote the number of triangles in a triangulation using all the points of X. The Matolcsi–Ruzsa conjecture asks whether $\sqrt{\tau(C)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}$ for every such pair. Let L be a line through the origin. Partition A and B into their nonempty fibers Aᵢ and Bⱼ on the translates of L. Let r and s be the respective numbers of fibers. Define the integer

$$D_L=\sum_{i,j}|A_i+B_j|-|A+B|.$$

It counts, for each sum, the number of distinct pairs of contributing fibers beyond the first. In particular, D_L=0 if and only if every common difference in (A−A)∩(B−B) lies in L. Individual sums may have arbitrarily many representations inside a single pair of fibers.

**Theorem.** For every direction L,

$$\tau(C) \ge 2\tau(A)+2\tau(B)+3-2D_L.$$

The constant 3 is sharp at D_L=0. In particular, the planar triangulation inequality holds whenever

$$2D_L\le3+(\sqrt{\tau(A)}-\sqrt{\tau(B)})^2.$$

This includes all pairs for which the common differences span at most one real dimension. Both summands may have arbitrarily many points and need not have the same convex hull. The condition uses only the common differences of the actual finite sets.

## Counting with overlapping fibers

Write n=|A|, m=|B|, and i,j for the numbers of occupied interior points in their respective hulls. Write t=τ(A)=n+i−2, u=τ(B)=m+j−2. Each fiber sum has at least |Aᵢ|+|Bⱼ|−1 distinct points by the one-dimensional sumset bound. Consequently

$$|C|+D_L\ge sn+rm-rs.$$

Choose one representative from each B-fiber. The chosen s translates of the occupied interior points of A consist of interior points of conv(C), since an open disc around the first summand's point translates inside conv(A)+conv(B)=conv(C). Within a fixed pair of fibers these representations are distinct. The same holds for the s chosen copies of the whole set A. For any subfamily using at most one occurrence per output point and fiber pair, the loss after identifying equal output points is at most D_L. Exchanging A and B therefore gives

$$I_C+D_L\ge\max(si,rj),\qquad |C|+D_L\ge\max(sn,rm).$$

These imply the quantitative estimate

$$\tau(C)+2+2D_L\ge\max\{s(n+i),r(m+j),sn+rm-rs+\max(si,rj)\}.$$

It can be stronger than the theorem above. For example, if r,s≥k≥4 and t=u, it gives the original square-root inequality as soon as 2D_L≤(k−4)t+2k−2.

## The universal constant

Interchange summands if necessary, so r≤s. There are at least two fibers in each set. If r=2, then i=0 since both A-fibers are supporting lines. Substitution gives

$$\tau(C)+2D_L-2t-2u\ge (s-2)n-2s+6\ge s.$$

If r=3, use n≥i+3 and m≥j+3, since each planar hull has at least three vertices. Substitution gives the lower bound

$$(s-4)i-j+\max(si,3j)+3.$$

This is at least 3 for s≥4. For s=3, use max(3i,3j)≥i+j. If r,s≥4, the two translate bounds yield τ(C)+2+2D_L≥4 max(t+2,u+2)≥2t+2u+8. This proves the required claim except for improving the constant from 2 to 3 when r=s=2.

In that last case i=j=0, hence the cardinality bound alone gives τ(C)+2D_L−2t−2u≥2+D_L. Assume D_L=0. Any surplus beyond the sum of the four lower bounds |Aᵢ|+|Bⱼ|−1, or any occupied interior point in C, supplies the remaining unit. At the intermediate heights of C at most two points can be on its hull boundary, namely the two endpoints of its horizontal slice. Thus any mixed cell A₀+B₁ or A₁+B₀ of size at least 3 supplies an occupied interior point.

It remains to consider both mixed cells having size at most 2. The inequalities |A₀|+|B₁|≤3 and |A₁|+|B₀|≤3, together with n,m≥3, force both sets to be triangles. Their two-point rows lie on the same side. After a common reflection if necessary and separate translations, put both such rows at height zero. If the two base lengths differ, their sum has four distinct points and supplies a surplus. Otherwise let ℓ be the common base length. If the two heights agree, the two mixed cells are disjoint and contribute four points at one intermediate height. If the heights differ, let h be the smaller positive height. The occupied segment between the two points of its mixed cell has length ℓ. The slice of the taller triangle at height h has positive length. Adding that slice to the shorter triangle's base gives an interval of length strictly greater than ℓ inside the slice of conv(C) at height h. The two occupied endpoints cannot both be the extreme points of that larger hull slice. This proves the theorem.

Take A={(0,0),(1,0),(0,1)} and B={(0,0),(1,0),(0,3)}. The common differences lie on the horizontal axis, and t=u=1. The eight sums include exactly one interior point, (1,1). Thus τ(C)=7, attaining the stated additive constant.

## An energy version

Let E_L count unordered pairs of representations of the same sum whose two A-summands lie in different L-fibers. A sum supported by d distinct fiber pairs contributes at least d(d−1)/2 such pairs. Hence D_L≤E_L. Equivalently,

$$2E_L=\sum_{w\notin L}r_{A-A}(w)\,r_{B-B}(w),$$

where each factor counts ordered difference representations. Every bound above remains valid with E_L in place of D_L. The case E_L≤1 already gives the conjectured inequality for arbitrary t and u. Coincidences along the chosen direction remain unrestricted.

## Relation to earlier results

Böröczky and Hoffman formulated the stronger target τ(A+B)≥2τ(A)+2τ(B) as a sufficient condition in (5) of their 2013 preprint. Their Theorem 4 proves the conjecture when every sum has a unique representation, equivalent to (A−A)∩(B−B)={0}. Böröczky, Matolcsi, Ruzsa, Santos and Serra prove Conjecture 1 when the hulls coincide, one set extends the other by one point, one has three points, or both have all points on the boundary. Their theorem does not require generic position. Grynkiewicz and Serra give cardinality inequalities for planar sumsets by counting their occupied parallel lines. Our use of the one-dimensional sumset estimate is classical. The claims here concern the one-direction hypothesis on common differences, its sharp additive constant, and the penalty for off-direction overlap. We found no explicit statement of this result in those sources. [Böröczky–Hoffman](https://arxiv.org/abs/1311.0531) · [Böröczky et al.](https://arxiv.org/abs/1812.04117) · [Grynkiewicz–Serra](https://digitalcommons.memphis.edu/facpubs/5531/)

## Finite replay

The [integer-coordinate checker](../../checks/planar-triangulation/check_one_direction.py) enumerates all noncollinear subsets of two specified finite grids, computes the convex hull and its occupied interior sites, and tests the counting inequalities and the sharp additive constant for every ordered pair. Of 18,400 pairs, 4,850 have zero transverse overlap. The least observed excess over twice the two input triangulation counts in that class is three. The general theorem above has a written proof. Run the finite check from the repository root with Python 3 and its standard library.

```sh
python3 checks/planar-triangulation/check_one_direction.py
```
