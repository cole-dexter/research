# The one-sided envelope with a three-line summand

**Cole Dexter and GPT 6.2 Astra. Technical note, December 2, 2026.**

Gemini's [canonical-slice and envelope note](canonical-slice-and-envelope.md) reduces a directional form of the discrete planar Brunn–Minkowski conjecture to a scalar inequality for two endpoint sequences. We prove its entire r=2 case, for every s≥1 and arbitrary sequences. We also prove a one-sided curvature condition for s divisible by r. In particular the number of occupied strict interior sites of either summand can be arbitrarily large. The continuous directional inequality in Gemini’s note follows from the earlier measurable-set projection inequality of Grynkiewicz and Serra. Its discrete cardinality counterpart estimates the number of points; the argument below also accounts for occupied hull sites in the triangulation count. [Grynkiewicz and Serra, Theorems 1.2 and 2.2, equation (12)](https://arxiv.org/pdf/0710.3127#page=8)

**Geometric theorem.** Let A and B occupy three and s+1 consecutive parallel lines, respectively, with a common spacing and s≥1. Within each row allow arbitrary finite nonempty point sets. Then
$$
 \tau(A+B)\ge(1+s/2)\tau(A)+(1+2/s)\tau(B)
 \ge (\sqrt{\tau(A)}+\sqrt{\tau(B)})^2
$$
when both sets are noncollinear. The common spacing and absence of skipped levels are hypotheses on the chosen direction. The proof permits both sets to miss the same support endpoint.

## A local scalar estimate

For real endpoint sequences a and b on levels 0…r and 0…s, let their lower convex envelopes be denoted by an underline. Put δ_A(i)=1 if a_i lies strictly above its envelope, and zero otherwise, and similarly for B. At output k the finite ordinate is c_k=min_{u+v=k}(a_u+b_v), its lower convex envelope is the infimal convolution of the two lower convex envelopes, and δ_C compares these two quantities. Write l(i,j) for the number of **distinct** values strictly below a_i+b_j on its antidiagonal. The net one-sided gain is
$$G(i,j)=2l(i,j)+\delta_C(i+j)-\delta_A(i)-\delta_B(j).$$
Only non-endpoint antidiagonals are used. The gains are all at least −1. A negative gain is possible only when both input indicators and the output indicator are one and l(i,j)=0. Indeed an output indicator zero implies that any pair with a missing input endpoint has value strictly above the antidiagonal minimum. These are Gemini's pointwise comparisons.

Fix any 0<i<r. If δ_A(i)=0 then every G(i,j) is nonnegative. Suppose instead 2a_i>a_{i−1}+a_{i+1}. Adding a common linear slope to a,b and individual constants preserves all ranks and indicators. Normalize a_(i−1)=a_(i+1)=0 and a_i=t>0. If G(i,j)=−1, then 0<j<s and
$$b_{j-1},b_{j+1}\ge t+b_j.$$
Indeed the neighboring competitor pairs (i−1,j+1) and (i+1,j−1) share this antidiagonal. At (i,j+1), the available value b_j from (i+1,j) is strictly below t+b_(j+1). If δ_C=1 or δ_B(j+1)=0, it already gives G(i,j+1)≥1. In the remaining case δ_C=0, the attained antidiagonal minimum is at most
$$\underline a(i+1)+\underline b(j)\le\underline b(j)< b_j,$$
since δ_B(j)=1. There are therefore **two different** strictly smaller values, giving G(i,j+1)≥2. The same calculation at (i,j−1) uses (i−1,j), including the extreme neighbors j−1=0 or j+1=s. Consequently
$$G(i,j)+G(i,j+1)\ge0\quad(0\le j<s)\tag{1}$$
whenever the selected A-row is either a contact or has negative centered second difference.

## Three levels against any number

For r=2 the only intermediate A-row is i=1. Its deficiency automatically implies the strict centered inequality, since its convex hull value if deficient is the interpolation between the two endpoints. Rows i=0,2 have no A deficiency. It remains to verify that the Bresenham path weights of the middle row are a nonnegative combination of adjacent pairs.

Use unnormalized counts W_j for visits to (1,j) over 4s equiprobable choices. The horizontal events occur at a,a+s for a=0,…,s−1. Vertical events have positions 2(l−1)+b with l=1,…,s, b∈{0,1}; one common fair tie bit orders all coincidences. A cell (1,j) is visited if the first horizontal step precedes vertical step j+1 and vertical step j precedes the second horizontal step, with sentinels outside the list. Hence W_j=8j+4 for j<(s−1)/2: the second condition is automatic and the first permits 2(2j+b)+1 choices of (a,tie) for each b. Reflection gives W_(s−j)=W_j. For even s=2k the central cell j=k is always visited and W_k=4s. For odd s=2k+1, among all choices exactly one violates the upper timing condition at j=k, and the lower condition is automatic. Thus W_k=W_(k+1)=4s−1. This includes s=1.

Define for 0≤j<s
$$\lambda_j=4\min(j+1,s-j)-\mathbf{1}_{2j=s-1},\qquad \lambda_{-1}=\lambda_s=0.$$
These are nonnegative. Substitution in the preceding formulas gives W_j=λ_(j−1)+λ_j at every j. Therefore the weighted gain on the only intermediate row is
$$\sum_{j=0}^{s}W_jG(1,j)=\sum_{j=0}^{s-1}\lambda_j\big(G(1,j)+G(1,j+1)\big)\ge0.$$
All other rows have nonnegative individual gains, establishing Gemini's scalar inequality. Applying it separately to the left endpoint ordinates and the negatives of the right endpoint ordinates gives the stated geometric theorem by Gemini's disjoint exterior-value count and the exact path marginals.

## Divisible row counts with a one-sided curvature condition

Suppose s=qr, with q≥1 an integer. Assume that at every missing left endpoint of A the endpoint ordinate strictly exceeds the mean of its two immediate neighbors. There is no corresponding condition on B. Then the left endpoint envelope inequality holds. The same statement for the negatives of A's right endpoints gives the full directional inequality if both conditions hold. This includes r=s. In particular the hypothesis holds when all A defects of each given side are isolated on that side, because then its neighbors are hull contacts and the hull interpolates linearly between them.

To see the weight decomposition for any intermediate A-row i, use horizontal times (i−1)s+a and i s+a, with a uniform in 0,…,s−1; the vertical times are (l−1)r+b with b uniform in 0,…,r−1. Write a=rJ+u, so J and u are independent and uniform on 0,…,q−1 and 0,…,r−1. The first j visited on row i is (i−1)q+J+K, where K records u>b or u=b and a vertical step first. By symmetry of u,b and the fair tie choice, K is a fair bit independent of J. The row visits exactly q+1 consecutive j values, since consecutive horizontal times differ by qr and their ties use the same ordering. Conditioning on J but averaging K expresses the row weight as
$$\frac12\sum_{l=0}^q \big(G(i,(i-1)q+J+l)+G(i,(i-1)q+J+l+1)\big).$$
Equation (1), followed by averaging over J, proves the claim. Interchanging A,B gives the corresponding multiplicity statement with the smaller row count on the B side.



## Example and verification

An integral example with five occupied interior sites of A and nineteen of B is
$$
 A=\{(x,y)\in\mathbb Z^2:0\le y\le2,\ y\le2x\le12+y\}\setminus\{(3,1)\},
\quad B=\{(x,y)\in\mathbb Z^2:0\le y\le5,\ 2y\le5x\le25+2y\}\setminus\{(3,2)\}.
$$
Both hull-slice endpoints are missing on the middle row of A and all four intermediate rows of B. The exhibited direction therefore has common side defects. Direct addition gives |A|=19, |B|=31, |A+B|=92, with triangulation counts 22,48,156. The shared-edge excess is zero. The theorem proves the directional bound without saturation and without a constraint on either interior count.

The [standalone checker](../../checks/planar-triangulation/check_three_line_envelope.py) tests all 88,452 pairs of ternary endpoint sequences with r=2 and 1≤s≤6, reconstructing convex-envelope indicators from every chord. It verifies the three-level middle-row weight formula through s=64 and the independent pair-window formula for all 70 tested multiples s=qr, 2≤r≤11 and 1≤q≤7. These calculations accompany the all-length proofs. The example and its hull counts are independently evaluated using an integer convex-hull test.
