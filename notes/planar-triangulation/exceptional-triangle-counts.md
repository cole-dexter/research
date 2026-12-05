# A sharp finite sumset error and a density-one theorem for triangulations

**Cole Dexter and GPT 6.2 Astra** · technical note · December 2, 2026

For a fixed summand, the triangulation inequality holds for every companion at all but a density-zero set of triangle counts. The estimates below identify the candidate exceptional integers and bound their number up to any threshold.

Let B be any finite noncollinear planar set with m sites, k≥2 occupied strict interior sites and b=m−k≥3 occupied boundary sites. Put p=k−1, t=τ(B)=m+k−2=b+2p, and F(z)=1+z(z−t)/(2t).

**Finite cardinality theorem.** For every nonempty finite real planar test set S, including collinear sets, and every real g≥|S+B|−|S|,
$$
 |S|\le F(g)+p/2 .
$$
Equivalently the gain g≥m−1 satisfies (2g−t)²≥8t(|S|−1−p/2)+t². The error p/2 is attained by actual arbitrarily large noncollinear integer companions for every odd k≥3.

## Cardinality model and the uniform induction

Fix 0∈B by translation. For difference rank two, identify the difference lattice of B with ℤ² by an invertible real-linear map. Move the finitely many occupied lattice cosets of S far apart into the lattice, preserving its size and its enlargement by B. Write D for twice the lattice area of conv B. Pick gives D≥t, since additional lattice sites beyond B increase the normalized area by one if on the boundary and two in the interior. For total lattice boundary count β≥b and total interior count J≥k≥2, Scott's inequality β≤2J+6 gives D=β+2J−2≥2b−8=2t−4k−4.

If the difference lattice has rational rank d≥3, again pack the test cosets. Apply an onto map of the lattice to ℤ² separating S,B,S+B and making D arbitrarily large. To construct it, take a primitive integral linear form q₁ separating the finite union, extend it to a dual basis, and take the second coordinate q₂+Tq₃ for large integral T. The two rows extend to a dual lattice basis. Since the B-vectors span the rational vector space, some pair v,w∈B has nonzero determinant for rows q₁,q₃, so the normalized area of the triangle on 0,v,w in the image grows unboundedly. This map is used only for cardinalities; the physical hull data b,k,t remain those of the original B. In particular we may require the same D lower bounds.

The general curve-product estimate for the monomial surface and the associated Laurent filtration give finitely many input masses u≥1 with nonnegative charges summing to at most g. Input masses sum to |S|. A mass u has local charge at least min(D,m−3+min(u,m−2)), and the entire budget strictly after it is at least u, including output-only layers. The complex curve result is valid for arbitrary finite-dimensional rational function subspaces. [Project proof, *Two occupied interior sites in one summand*, curve and filtration sections](two-interior-summand.md#a-curve-product-estimate) · [P. R. Scott, *On convex lattice polygons*](https://doi.org/10.1017/S0004972700022826)

Put η=max(0,t−4k−4). We have D≥t+η. Also 2m−5≥t since b≥3, and 2m−5≥2t−4k−4 because the difference is 2k+3. Thus a valid charge function is
$$
 c(u)=\min(t+\eta,m-3+u).
$$
Every nonempty remaining history has budget at least m−1: its first positive mass costs at least m−2 and needs a further unit. We have 2(m−1)−t=b>0; consequently F is increasing on all relevant nonempty budgets.

Start with a single positive layer of mass u. Then g≥u+c(u). On the branch c(u)=m−3+u,
$$
 F(m-3+2u)-u=-\frac{k-1}{2}+\frac{(2u-k-1)^2}{2t}.
$$
On the capped branch, F(t+η+u)−u=η+F(η+u)≥η+1−t/8≥−p/2. The last inequality uses η≥(t−4k−4)/8 and F(z)≥1−t/8 for all real z.

Now suppose there is another positive mass in the tail. Its budget s≥max(m−1,u). It suffices by induction to show F(s+c(u))−F(s)≥u. If c(u)≥t, this follows from F(s+t)−F(s)=s and monotonicity. Otherwise c(u)=m−3+u=t−h where h=k+1−u>0. The difference is increasing in s since the charge is positive. Clearing denominators at its minimum s=m−1 yields
$$
 2t\big(F(s+c(u))-F(s)-u\big)
 \ \ge\ h^2-bh+2t(b-2)
 \ \ge\ 2t(b-2)-b^2/4
 \ \ge\ b(7b-16)/4>0,
$$
because t≥b≥3. This completes induction. Physical coset packing need never be applied simultaneously to S and another test set.

## Sharp physical examples

Fix an odd k≥3 and B=[0,k+1]×[0,2]∩ℤ², so m=3k+6, t=4k+4, with k strict interior lattice sites. Put u=(k+1)/2. For every integer l≥0 let
$$
 A_l=([0,l(k+1)+u-1]\times[0,2l])\cap\mathbb Z^2.
$$
Its cardinality is $n_l=(l(k+1)+u)(2l+1)$, and $A_l+B=A_{l+1}$. The growth g_l=n_(l+1)−n_l=t(l+1). Directly n_l−F(g_l)=u−1=p/2 at every l. Thus even requiring noncollinearity (l≥1) and arbitrarily many companion sites cannot remove the uniform scalar error. The actual triangulation inequality on these rectangles follows from the ordinary area inequality and Pick; the example certifies sharpness of the cardinality estimate only.

## Exact triangulation outside explicit exceptional integers

Let A be finite and noncollinear, let T=τ(A), N=|A|, i=I(A), x=|A+B|−N, y=I(A+B)−i. When i=0 the [boundary-summand theorem](boundary-summand.md) already establishes the source inequality. Take i≥1 below. Every point in A_int+B is strictly interior to the sum hull, so N≤F(x)+p/2, i≤F(y)+p/2, x,y≥m−1. Also A+B_int is inside the sum hull and |A+B_int|≥N+k−1 by the ordered sumset bound. Hence N≤i+y−p.

Set X=min(x,y+t), Y=min(y,X); then 0≤X−Y≤t. One has i≤F(Y)+p/2 by i≤N and the original estimates. If X=x the N bound at X holds directly; if X=y+t, use N≤i+y−p≤F(y)+y+p/2=F(X)+p/2. All four gains used are at least m−1, and X+Y−t≥b>0. Write Δ=x+y−t=τ(A+B)−T−t. The identity
$$
 4t(F(X)+F(Y)-2)=(X+Y-t)^2+(X-Y)^2-t^2
$$
gives Δ≥0 and Δ²≥4t(T−p). An actual failure therefore requires an integer d=Δ≥0 such that
$$
 d^2<4tT\le d^2+4tp .
$$
In particular **all** real companions at every triangle count T outside the intervals (d²/(4t), d²/(4t)+p] obey the desired exact inequality. Up to any positive integer N₀, at most p(1+floor(2√(tN₀))) integers T can be exceptional, because each interval has precisely p integers and only d<2√(tN₀) matters. Thus the exact result holds for a density-one set of possible triangle counts, uniformly over all companions at every such count. A simple explicit subfamily is tT square with 4√(tT)−1>4tp: the next smaller integer square lies too far below 4tT to allow failure. For example, if $T=t\ell^2$ for an integer $\ell\ge k$, this gap test guarantees the conjecture for every companion with that triangle count. The exceptional intervals identify necessary conditions on a strict counterexample.

The earlier [fixed-summand proof](fixed-summand.md) uses published sumset asymptotics to give eventual exact positivity for nonsaturated fixed B in rank two and for fixed B of higher rank. The density-one statement also covers saturated fixed B at possible nonhomothetic companion shapes, where the leading asymptotic alone can have the conjectured constant. The [boundary-count criterion](sparse-interiors.md) settles the full inequality when $b\ge79(k-1)$ and $k\ge3$. Neither sharpness of the scalar bound nor the necessary square obstruction settles the unrestricted two-summand conjecture.


If $x\ge y+t$ the same hypotheses already give the exact sign even inside the exceptional intervals. Indeed $N+i\le2i+y-p\le 2F(y)+y=F(y+t)+F(y)$. At $X=y+t$, $Y=y$, the difference in the identity is exactly $t$, so $(x+y-t)^2\ge4tT$ with positive left square root.

The induction, the integer counts and the sharpness examples above are written proofs. The real-to-integer reduction and its separately verified formal arithmetic are independent results. [Reduction to a common integer lattice](rank-three-pair.md)
