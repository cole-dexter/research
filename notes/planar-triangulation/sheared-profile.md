# Equal-length endpoint profiles differing by an affine function

**Cole Dexter and GPT 6.2 Astra. Technical note, December 2, 2026.**

Let $a=(a_0,\ldots,a_N)$ be real, $N\ge1$, and let $b_j=a_j+\lambda j+c$. For the one-sided functional of the [Gemini canonical-slice note](canonical-slice-and-envelope.md), one has
$$
                         \Phi_{N,N}(a,b)\ge0 .
$$
The statement allows ties among sampled values and shared slopes of the two lower hulls. Adding arbitrary independent affine functions to a common starting profile is equivalent to the stated hypothesis. The ordinary triangle-count application uses the result separately for the two lower endpoint arrays and the negatives of the two upper endpoint arrays. The slopes and intercepts may differ between these two applications. Rows must be consecutive at a common spacing in the chosen direction, as in the canonical-slice theorem. The arrays may have different sets of sampled sites strictly between their endpoints.

## Central values and the transported chords

The intercept of $b$ adds the same constant to every value on a sum level, and we drop it. If $\lambda<0$, interchange $a,b$; the equal-length functional is symmetric and the new slope is positive. If $\lambda=0$, the [self-profile theorem](self-profile.md) applies directly. Assume $\lambda>0$. Write $f$ for the linear interpolation of $a$, $L$ for its lower convex envelope, $J=\{i:a_i=L(i)\}$ and $D=N+1-|J|$. The two input graphs have the same contact indices $J$. On level $k$, let $S_k=\{a_i+b_j:i+j=k\}$, $c_k=\min S_k$, and let $\delta_k$ indicate that $c_k$ is strictly above its lower convex envelope. Write $R_k^-,R_k^+$ for the numbers of distinct elements of $S_k$ strictly below the central values obtained by assigning the $b$ coordinate to $\lfloor k/2\rfloor,\lceil k/2\rceil$, respectively. On even levels these coincide. With $1\le k<2N$, equal-length paths visit the even center with probability one and split equally between the two odd centers. Hence
$$
              \Phi_{N,N}(a,b)=\sum_k(R_k^-+R_k^+)+\sum_k\delta_k-4D.\tag{1}
$$

Use the ear deletion between each pair of consecutive contacts of $a$ from the [self-profile proof](self-profile.md). In a gap with $d$ missing sites, it supplies $d$ chords, including the base chord. For a chord whose endpoint indices are $j<i$, put its level $k=i+j$, and orient it with $b$ assigned to $j$. The candidate $a_i+a_j+\lambda j$ is strictly below both central values, since the unshifted chord midpoint is strictly below $f(k/2)$ and $j\le\lfloor k/2\rfloor$.

These give $D$ distinct pairs (level, value). To see why tilting preserves distinctness, consider two recorded chords with the same midpoint abscissa. They must belong to the same gap. The earlier chord replaces two segments and has no surviving chain vertex in its open horizontal span. All vertices available to the later deletion are among those surviving the earlier one. The later chord contains their common midpoint strictly between its endpoints, so it contains the whole earlier interval. The chords cannot have identical endpoints: a pair which has already become consecutive cannot be joined by deleting another intermediate vertex. The unshifted chord heights at the common midpoint strictly decrease in deletion order, by the successive lowering argument in the self-profile proof. Their tilts $\lambda j$ are nonincreasing because their left indices are nonincreasing. Their tilted heights therefore remain strictly ordered.

## Lower contacts at simultaneous edge slopes

Use maximal lower faces, retaining the indices of every sampled contact on each face. In the lower boundary of the sum of the two graph hulls, an edge of a given slope is obtained by adding the faces exposed by that slope. If only one input has an edge there, the other supplies a single vertex. If both have an edge, write $U\subset J$ for the contact indices on the first edge of $a$ and $V\subset J$ for the corresponding edge of $b$, indexed in the original sequence. Their underlying slopes in $a$ are respectively $p$ and $p-\lambda$. By convexity,
$$
                          u:=\max V\ \le\ L_0:=\min U .
$$
This relation allows the two original faces to share their endpoint. The actual occupied contact levels along the output edge are exactly $U+V$: equality in the exposed sum requires both input points to lie on their exposed faces, and all such sums attain the output face.

Select as reference contacts on this edge the two sets $L_0+V$ and $U+u$. They meet only at $L_0+u$, jointly include both extreme levels, and have $|U|+|V|-1$ members. Let $E_p=|U+V|-|U|-|V|+1$ count its remaining contact levels. Set $E=\sum_p E_p$ over the slopes shared by the two input lower hulls. On every lower edge, count its reference contacts minus one. This gives the number of contacts added along that edge from its left endpoint; whether one or both inputs supply an edge, it equals the sum of the analogous input counts. Adding over edges yields $2|J|-1$ distinct reference contacts on the whole output chain, including both global endpoints. Thus the total number of missing contacts is
$$
                       \sum_k\delta_k=2N+1-(2|J|-1+E)=2D-E .\tag{2}
$$

At each of the $E_p$ remaining contact levels, any attaining pair satisfies $i>L_0$ and $j<u$, since otherwise the level belongs to the reference contacts. Thus
$$
                          j<u\le L_0<i .
$$
No central pair attains the minimum, since its two indices differ by at most one. The minimum consequently supplies one more strictly cheaper value in both central ranks. It cannot equal an earlier oriented chord value: if it did, both endpoints of that chord would have to be original lower contacts in the exposed faces, and $L_0\in J$ would lie strictly between them. All chords used above lie within one gap of consecutive contacts. Different remaining levels on each shared face are distinct, and all lie in interiors of disjoint output-face abscissa intervals. Altogether
$$
              \sum_k R_k^-\ge D+E,\qquad\sum_k R_k^+\ge D+E.
$$
On each of the $N$ odd levels the lower of the two central values is itself an additional value strictly below the upper central value: their difference is $\lambda>0$. All the tickets already counted lie strictly below *both*, so this increases the combined rank count by at least $N$. Equations (1) and (2) therefore give $\Phi_{N,N}(a,b)\ge E+N$ whenever $\lambda\ne0$. The self-profile bound at zero tilt is $\Phi_{N,N}(a,a)\ge E$, with the same numerical $E=2D-\sum_k\delta_k$.

The additive term $N$ is sharp for every length. Choose $a_i=i^2$ and $b_i=i^2+i$. All input sites are lower contacts and the respective lower edge slopes are odd and even integers, so $D=E=0$. The fiber cost as a function of $j$ is $(k-j)^2+j^2+j$, with continuous minimum at $k/2-1/4$. The even central site has rank zero. At odd levels the two central sites have ranks zero and one. Hence $\Phi=N$.

The [exact checker](../../checks/planar-triangulation/check_shear_examples.py) counts both central ranks from distinct sums and identifies the shared-face excess from the exposed contact sets. It replays 7,623 signed integer and half-integer tilts and a separate example with tied slopes. The proof covers every real tilt and every length.

An [independent breakpoint replay](../../checks/planar-triangulation/check_sheared_profile.py) covers all real tilts for each of 1,092 input profiles. It evaluates 27,164 critical values and intervening intervals, including 1,860 nonzero tied-slope cases with positive contact excess.
