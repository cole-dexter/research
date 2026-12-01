# Finite two-site filters preserve a zero Werner moment profile

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

Let $P=|\Omega\rangle\langle\Omega|/3$, $Q=(I-P)/8$ and $H_t=I-3tP$ for qutrit pairs, with $\Omega=\sum_{j=0}^2|jj\rangle$. At $n$ sites the model state is
$$
 \rho_{t,n}=(1-1/(3t))Q^{\otimes n}+(3tn)^{-1}\sum_i P_i Q_{\ne i}.
$$
Its unfiltered $H_t^{\otimes n}$ expectation is zero.

**Theorem.** For $(41+2\sqrt{214})/165\le t\le 1/2$, any partition of the sites into singletons and pairs may be chosen. On each block $J$ Alice and Bob may apply arbitrary complex filters $A_J,B_J$ on their respective $3^{|J|}$-dimensional spaces. Writing $K=\bigotimes_J(A_J\otimes B_J)$ in the physical order, one has
$$
 \operatorname{Tr}(H_t^{\otimes n}K\rho_{t,n}K^*)\ge 0 .
$$
Both filters may entangle the sites of a pair. The chosen partition is shared by the two laboratories. By linearity the bound holds for mixtures of such branches. This includes the entire four-site first-failure interval $[0.497912,0.5]$. The statement concerns a test on the specified model state. The four-copy endpoint on unrestricted Schmidt-rank-two inputs remains open.

## Proof of the pair inequality

For two active sites define $\tau_t=(6t-2)Q\otimes Q+P\otimes Q+Q\otimes P$ and $W_t=H_t\otimes H_t\otimes\tau_t$ with two output and two input copies. The usual matrix-element expansion of the Choi pairing, here with $\tau_t$ real symmetric, gives
$$
 \operatorname{Tr}(H_t^{\otimes2}(A\otimes B)\tau_t(A\otimes B)^*) =
 \langle\mathrm{vec} A,\mathrm{vec} B| W_t |\mathrm{vec} A,\mathrm{vec} B\rangle .
$$
Coordinates on each local factor of the right-hand side are ordered as output followed by input. It therefore suffices to decompose $W_t$ into operators with nonnegative product-vector expectations across the two laboratories.

The following table specifies the one-site factors by their eigenvalues on $I-P$ and $P$. The sign symbols are the partial transposes of the normalized projectors onto the symmetric and antisymmetric subspaces.

| Symbol | $I-P$ | $P$ |
|---|---:|---:|
| $+$ | $1/12$ | $1/3$ |
| $-$ | $1/6$ | $-1/3$ |
| $H=H_{1/2}$ | $1$ | $-1/2$ |
| $S=(2P+Q)/3$ | $1/24$ | $2/3$ |
| $Z=Q$ | $1/8$ | $0$ |

A four-symbol string denotes the product of its factors averaged under the two independent interchanges of the output sites and of the input sites. A string of just signs is the partial transpose of a positive operator and so has nonnegative product-vector expectation. $S$ is the isotropic twirl of $(|00\rangle+|11\rangle)/\sqrt2$, and $Z$ is the twirl of $|01\rangle$. In particular $S$ has Schmidt number at most two and $Z$ is separable. Therefore the strings $HHHS,\ HSHH,\ HHSZ$ have nonnegative product-vector expectation too. In detail, a product test of $H^{\otimes k}\otimes R$, for ancillary $R$ of Schmidt number at most two, reduces by contraction to a sum of tests of $H^{\otimes k}$ on vectors of Schmidt rank at most two. Reordering the four sites acts locally in both laboratories. Here $k=2,3$, so the known endpoint inequalities apply. These are the only external positivity theorems used. [Fraser–Huber–Pozsgay–Vona, two copies](https://arxiv.org/abs/2607.24309) · [Tomar, three copies](https://hexagonmath.org/2611.00464v1)

Finally $D_{ij}$ denotes the positive projector onto the sectors with exactly $i$ output Bell factors and $j$ input Bell factors. Set $e=1-2t$ and $f=3t-1$. The following weighted sum is exactly $W_t$.

| Operator | Coefficient |
|---|---|
| $D_{01}$ | $9e(15t^2-4t+2)/56$ |
| $D_{12}$ | $9ef(19t-2)/112$ |
| $--++$ | $54ef(75t-2)/7$ |
| $+-++$ | $36ef(99t+1)/7$ |
| $++--$ | $36e(4-3t)f/7$ |
| $HHHS$ | $16ef(111t-1)/231$ |
| $HHSZ$ | $8f(165t^2-82t+5)/7$ |
| $HSHH$ | $8ef(9t+2)/231$ |

Since all operators are diagonal in the sixteen common sectors, equality follows by substituting their one-site eigenvalues. The target eigenvalue with $i$ output and $j$ input Bell factors is $(1-3t)^i$ times $(6t-2)/64,1/8,0$ for $j=0,1,2$ respectively. The stated lower threshold is the greater root of $165t^2-82t+5$. The other factors are nonnegative in the stated interval ($15t^2-4t+2$ has negative discriminant). This proves the pair inequality.

## Disjoint blocks

For a block of size $m$ let $Y$ denote its filtered $H_t^{\otimes m}$ expectation on $Q^{\otimes m}$ and $X$ the same expectation on $\sum_i P_i Q_{\ne i}$. Then $Y\ge0$, since $Q$ is separable, the filter is local across laboratories, and $(H_t^{\otimes m})^\Gamma=(I-tF)^{\otimes m}\succeq0$ with $F$ the swap. We just proved $Z_J=X+m(3t-1)Y\ge0$ when $m=2$. For $m=1$, append an untouched site to the two-site result and use $\operatorname{Tr}H_t P=1-3t$, $\operatorname{Tr}H_t Q=1$. Expanding $\rho_{t,n}$ gives
$$
 3tn\operatorname{Tr}(H_t^{\otimes n}K\rho_{t,n}K^*) =
 \sum_J Z_J\prod_{L\ne J}Y_L \ge 0.
$$
In particular a second, independently entangling pair can be filtered at the same time as the first.

## An exact model with a first sharp contact followed by a first zero

Set $s=499/1000$, let $g(t)=(1-2t)(1-t)^3$, and define $p=(1-g(s))/(3s)=1001752001/1500000000$. Consider the four-site density operator
$$
 \sigma_p=(1-p)Q^{\otimes4}+\frac p4\sum_i P_iQ_{\ne i}.
$$
Its expectation curve is $f(t)=1-3pt$. Since $(1-g(t))/t=5-9t+7t^2-2t^3$ is strictly decreasing on $(0,1/2]$, the line $f$ lies strictly above $g$ until $s$, meets it transversely at $s$, then lies strictly below. It first vanishes at $z=500000000/1001752001\in(s,1/2)$ and reaches $-1752001/10^9$ at the endpoint. Thus the lower envelope of this line and $g$ follows the exact product-core curve through $s$ and nevertheless crosses zero later.

Both contacts survive all filters on a matching of singletons or pairs. At $z$, the earlier theorem applies directly, since $p=1/(3z)$. At $s$ we prove the stronger, shifted statement
$$
 \operatorname{Tr}\big[(H_s^{\otimes4}-g(s)I)K\sigma_p K^*\big]\ge0
$$
for every pair of disjoint two-site bilateral filters $K=(A_1\otimes B_1)\otimes(A_2\otimes B_2)$. Identity filters give equality. Copy permutations cover every matching, and singleton filters are included by factorization within their pair. The lower envelope illustrates a limitation of these scalar and filtering tests. Whether $\sigma_p$ can arise by twirling rank-two pure inputs is a separate condition.

To verify the shifted inequality, give a new letter $U$ to the separable isotropic twirl of $|00\rangle$. Its two eigenvalues are $(1/12,1/3)$. A local atom is either a projector $D_{ij}$, a sign string, or a four-letter string over $H,S,Z,U$ with one to three copies of $H$ and at most one $S$. Every such atom has nonnegative product-vector expectation by the proof above. For the two clusters, the symmetrized product $(X\otimes Y+Y\otimes X)/2$ of two local atoms is therefore nonnegative on the matching filters.

For cluster sectors $(i,j)$ and $(k,l)$, where each ordered pair counts output and input Bell hits, the Choi operator of the shifted test has eigenvalue, after scaling by $4\cdot8^4/p$,
$$
 \big[(1-3s)^{i+k}-g(s)\big] \times
 \begin{cases}
 4(1-p)/p & j+l=0,\\
 8 & j+l=1,\\
 0 & j+l\ge2 .
 \end{cases}
$$
There are 45 unordered pairs of the nine cluster sectors. The checker gives 44 symmetrized atom products, solves for their weights in rational arithmetic, verifies strict positivity of every weight, and verifies equality in all 45 sectors.

For clarity, the unresolved rank condition in this example has an exact interpretation. The state $\sigma_p$ has Schmidt number at most two if and only if some normalized rank-at-most-two matrix $C$ with every two-site partial trace zero obeys $\sum_i\|\operatorname{Tr}_i C\|_F^2\ge 3p$. Indeed, any pure vector in a decomposition of $\sigma_p$ has no component in a sector with two or more Bell hits, hence is pair-traceless. At least one vector has Bell-hit probability at least the average $p$. Conversely, twirl such a vector under independent one-site isotropic twirls and site permutations. This produces $\sigma_{p'}$ with $3p'=\sum_i\|\operatorname{Tr}_i C\|_F^2$. Mix with the separable state $Q^{\otimes4}$ to reach any $p\le p'$. This is a concrete instance of the previously posed pair-traceless endpoint problem. [Pair-traceless slice and prior work](pair-traceless.md)

## Replay

From the repository root, run `python checks/four-copy-werner/two-site-filters/check_two_site.py` using Python 3. Its only dependencies are standard-library rational arithmetic and elementary combinatorics. It verifies the sixteen rational-polynomial identities at four distinct rational parameters, sufficient because their degrees are at most three. The factorization above proves positivity throughout the interval. The same command checks the 45 rational identities for the fixed shifted model. [Rational identity checker](../../checks/four-copy-werner/two-site-filters/check_two_site.py)
