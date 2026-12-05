# Single arches with a turn in the profile difference

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let $a,b$ be two single-arch profiles of the same integer length $N$: every interior ordinate lies strictly above the chord joining that profile's endpoints. Put $\phi_i=b_i-a_i$. Write $S_k=\{a_i+b_{k-i}\}$ over valid indices, counting distinct values. At level $k$ the two central values $c_k^-,c_k^+$, listed in weakly increasing order, come from index pairs $(\lfloor k/2\rfloor,\lceil k/2\rceil)$ and its reversal. In particular they coincide for even $k$. Write
$$
 R=\sum_{k=1}^{2N-1}\sum_{z\in S_k}
       (\mathbf1_{z<c_k^-}+\mathbf1_{z<c_k^+}).
$$
Gemini's single-arch formula gives $\Phi_{N,N}=R-2(N-1)$. An odd level $k=2m+1$ has unequal central values exactly when $\phi_m\ne\phi_{m+1}$. [Single-arch formula and the monotone-difference theorem](isolated-defects-and-single-arch.md#2-equal-length-single-arch-profiles-with-adjacent-defects)

## One turn at an arbitrary index

**Theorem.** Suppose the difference $\phi=b-a$ is first weakly nondecreasing and then weakly nonincreasing, or first weakly nonincreasing and then weakly nondecreasing. The turning index may be anywhere, including an endpoint, and ties are allowed throughout. Then
$$
            R\ge 2(N-1)+\#\{m:0\le m<N,\ \phi_m\ne\phi_{m+1}\}.
$$
Each of the two individual staircases has rank at least $N-1$. The statement allows any relative chord slopes. The proof extends Gemini's globally monotone orientation of self-profile ears by choosing the end with the smaller profile difference separately on each chord. [Monotone-difference precursor](isolated-defects-and-single-arch.md#2-equal-length-single-arch-profiles-with-adjacent-defects)

Swapping $a,b$ changes the sign of $\phi$ and exchanges the staircases. We may therefore assume $\phi$ is first nondecreasing and then nonincreasing. Its minimum on *every* interval $[i,j]$ is attained at an endpoint, including when the turning index lies strictly inside. These minima weakly decrease under inclusion.

Delete ears from the entire graph of $a$. Successively remove a site strictly above its two current neighbors' chord, and record that chord $(i,j)$. Such a site exists until only the endpoints remain, since a convex chain could not have every interior site strictly above the endpoint chord. Each deletion strictly lowers the previous linear interpolant at every point strictly inside the recorded chord. Hence $a_i+a_j$ is strictly less than twice the original interpolant at the midpoint. Chords with the same midpoint are nested, and their endpoint sums strictly decrease in deletion order. This gives $N-1$ chords. [Self-profile ear lemma](self-profile.md)

On each recorded chord choose the feasible sum
$$
       w_{ij}=a_i+a_j+\min(\phi_i,\phi_j)
             =\min(a_i+b_j,a_j+b_i).
$$
At an even level $i+j=2m$, the ear gives $a_i+a_j<2a_m$ and the interval minimum is at most $\phi_m$. Thus $w_{ij}<a_m+b_m$. At an odd level $i+j=2m+1$, it gives $a_i+a_j<a_m+a_{m+1}$. Both central indices lie in $[i,j]$, so
$$
 w_{ij}<a_m+a_{m+1}+\min(\phi_m,\phi_{m+1})=c_{2m+1}^-\le c_{2m+1}^+.
$$
This also handles the last chord $(0,N)$ when $N$ is odd. For nested chords at the same level the strictly decreasing unshifted endpoint sums and the weakly decreasing interval minima make all the chosen values distinct. Each of the $N-1$ level-value pairs therefore contributes once to each staircase. At every odd level with unequal central values the smaller central value contributes one further unit, distinct from every assigned pair. This proves the theorem, including $N=1$ where there are no ears and the formula is exact.

The turning index need not split either profile into strict arches. For example, fix any $N\ge3$ and $0<q<N$, take $a_0=a_N=0$, $a_q=N+1$, and every other interior ordinate $1$. Let $\phi_i=\min(i(N-q),q(N-i))$ and $b=a+\phi$. Both profiles are strict arches, $\phi$ turns at $q$ and has $N$ strict jumps. At least one of the two intervals meeting at $q$ has length at least two. Its interior sites lie below the endpoint chord in both profiles, since $\phi$ is affine on that interval.

## Why a fixed payment on each midpoint fails

Consider an ear-deletion triangulation $\mathcal T$ of $h=a+b$. At each level form $V_k(\mathcal T)$ from both orientations $a_i+b_j,a_j+b_i$ of its recorded chords with $i+j=k$, together with the two central values. Its capacity is the expression defining $R$ with $V_k$ replacing $S_k$, and hence is at most $R$. The example below shows that two rank units cannot always be assigned on the level of each chord, even when one chooses the triangulation adaptively.

Take
$$
 a=(0,4,2,2,1,6,0),\quad b=(0,7,6,2,6,1,0),\quad h=(0,11,8,4,7,7,0).
$$
The final split of *every* legal ear-deletion triangulation of $h$ is $q=3$. A final split requires that all previously removed sites on each of its two intervals were strictly above that interval's chord. Splits $1,2$ would put the right chord at $33/5$ or $6$ over site $3$, whose actual ordinate is $4$. Splits $4,5$ put the left chord there at $21/4$ or $21/5$. Split $3$ admits two triangulations on each side, giving exactly four distinct chord sets. Thus $(3,6)$ is forced. Its level $9$ has the four sums $2,2,12,2$ from $(3,6),(4,5),(5,4),(6,3)$, with the two central values $2,12$. The **entire** level supplies just one rank unit. Consequently no choice of triangulation or orientations can supply two units per chord on its own level.

The four capacities are $14,16,16,18$, all above the target $10$. The actual two staircase ranks are $15$ and $18$. The total capacity in this example exceeds the target for each triangulation. For differences with several turns, the proof of the theorem still works if, after a possible swap, there is a legal ear deletion of $a$ for which an endpoint attains the interval minimum of $\phi$ at every recorded chord. The outermost chord can be exempted: at level $N$, every interior sum $a_i+b_{N-i}$ strictly exceeds the affine interpolation between $a_0+b_N$ and $a_N+b_0$ and hence their minimum. This value differs from any proper-ear candidate on that level, since those candidates have two interior indices. [Two-turn bounds and the certificates for seven and eight intervals](two-turn-single-arch.md) · [Exact finite checks](../../checks/planar-triangulation/turning_arch_ears.py)
