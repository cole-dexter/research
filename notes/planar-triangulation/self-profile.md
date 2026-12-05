# The one-sided slice inequality for an arbitrary self-profile

Cole Dexter and GPT 6.2 Astra, using Cole Dexter and Gemini’s [one-sided envelope](canonical-slice-and-envelope.md).

Let $a=(a_0,\ldots,a_N)$ be any real sequence, $N\ge1$. For $0\le k\le2N$, let
$$
 S_k=\{a_i+a_j:0\le i,j\le N,\ i+j=k\},\qquad c_k=\min S_k .
$$
Let $f$ be the piecewise-linear interpolation of $a$ and $L$ its lower convex envelope. Set $D=\#\{i:a_i>L(i)\}$. Let $\delta^C_k$ be one if $c_k$ is strictly above the lower convex envelope of the sum profile and zero otherwise. Finally define
$$
       R_k=\#\{w\in S_k:w<2f(k/2)\}.
$$
Only distinct values are counted. For equal lengths all Bresenham paths visit $(m,m)$ at level $2m$; at $2m+1$ they split equally between $(m,m+1)$ and its reverse. This follows because both event lists have the same step $N$, with offsets between 0 and $N-1$, and the tie rule gives the two orders equal weight. For $a=b$ the two possible central values coincide. Thus the exact functional of Theorem 2(1) is
$$
             \Phi_{N,N}(a,a)=2\sum_{k=1}^{2N-1}R_k+
               \sum_{k=1}^{2N-1}\delta^C_k-4D.                 \tag{1}
$$

**Theorem.** For every real sequence, $\Phi_{N,N}(a,a)\ge0$. More precisely, let $J=\{i:a_i=L(i)\}$, which contains $0,N$. For every two consecutive indices $l<u$ in $J$, call $k$ an extra contact if $2l<k<2u$, $k\ne l+u$, and $\delta^C_k=0$. If there are $E$ such levels in total, then $\Phi_{N,N}(a,a)\ge E$.

**Proof.** The lower convex envelope of the sum profile at $k$ equals $2L(k/2)$. Indeed the convex hull of the graph sum is twice the original convex hull, or directly the infimal convolution of $L$ with itself equals $2L(\,\cdot\,/2)$ by convexity. Each level $2i$ for $i\in J$ is a contact. Between two consecutive contacts $l<u$, $L$ is affine. The sum of the two endpoint sites certifies contact at $k=l+u$. There are $2(u-l-1)$ other levels strictly between $2l$ and $2u$. Putting $d=u-l-1$ and summing over these gaps gives
$$
                     \sum_k\delta^C_k=2D-E .                  \tag{2}
$$

We show that the gap contributes at least $d$ distinct pairs $(k,w)$ with $w\in S_k$ strictly below $2f(k/2)$. If $d=0$ there is nothing to show. Otherwise consider the simple polygon between the interpolated chain from $(l,a_l)$ to $(u,a_u)$ and its lower chord. Every internal chain vertex lies strictly above the chord. Triangulating this polygon gives $d-1$ internal diagonals and the lower chord. The midpoint of each is below the interpolated chain, and its double is $(k,w)$ for a sum of two original sites. The internal diagonal midpoints are strictly above the lower chord, and distinct chosen edges have distinct midpoints.

Here is an elementary construction covering collinear successive chain sites as well. While any internal vertices remain, choose a vertex strictly above the joining segment of its two current neighbors, then remove it and record that joining segment. Such a choice exists because otherwise the current interpolant would be convex and hence at most its endpoint chord; every remaining interior vertex is an original site strictly above this chord. Each deletion replaces two segments by a chord strictly below them throughout their open horizontal span. The successive interpolants decrease, so every recorded midpoint is strictly below the original interpolant. Two recorded midpoints at the same abscissa have strictly decreasing heights in deletion order, because the earlier midpoint lies on an earlier interpolant and the later deletion strictly lowers the chain at that abscissa. All but the final joining segment have an endpoint strictly above the lower chord, hence have midpoint strictly above it. The last segment is the lower chord. This gives exactly $d$ distinct tickets for the gap. All their levels belong to $(2l,2u)$, so different gaps cannot duplicate a ticket.

At an extra contact $k$, the discrete minimum itself, $c_k=2L(k/2)$, supplies one further ticket at the lower-chord height. It is below $2f(k/2)$ because the chain is strictly above the chord throughout $(l,u)$. It is distinct from each internal-diagonal ticket and from the chord ticket, whose level is $l+u$. Extra contacts at distinct levels give distinct tickets. Consequently $\sum_k R_k\ge D+E$. Equations (1) and (2) now give $\Phi_{N,N}(a,a)\ge2(D+E)+2D-E-4D=E$, proving the theorem. No genericity assumption, distinct-sum convention change, or perturbation is needed.

In particular, this settles every self-profile, including every profile graph attaining the planar minimum-doubling bound. The dyadic arch realizes equality. For genuinely different endpoint arrays one cannot directly double the sides of a single polygon to obtain the required distinguished central sums.

The [exact checker](../../checks/planar-triangulation/check_self_profile.py) constructs each counted sum. It checks 29,520 ternary profiles, 250 signed integer profiles and 43 dyadic equality cases.
