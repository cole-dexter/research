# A discrete shear bound for bandwidth in every grid dimension

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note.

[Mingda Qiao's question on MathOverflow](https://mathoverflow.net/questions/361613) asks whether every $n$-vertex subgraph of the square grid has bandwidth $O(\sqrt n)$. The argument below works in every fixed dimension. It uses a shear, so that the ordering on each line parallel to the first coordinate is preserved.

**Related work.** [Open Math Agents PR #260239](https://github.com/lefttosolve2/open-math-agents/pull/260239) gives a closely related multiscale shear proof for dimension two using folded walks and fourth moments. We learned of that submission after deriving the planar argument below. This independent approach uses overlapping functions with flat tops, two future uniform shifts, and a higher moment estimate. The proof here is mathematical and has not been formalized in Lean.

## The bound

Fix $d=r+1\ge 2$. There is a constant $C_d$ such that for every finite $V\subseteq\mathbb Z\times\mathbb Z^r$ of size $n$, one can choose $h:\mathbb Z^r\to\mathbb Z$ with

$$
|h(y)-h(y')|\le 1\quad\text{if }\|y-y'\|_1=1,
\qquad
\max_{t\in\mathbb Z}\#\{(x,y)\in V:x+h(y)=t\}\le C_d n^{1-1/d}.
$$

Consequently every grid subgraph on $V$ has bandwidth at most $2C_d n^{1-1/d}$. Indeed, sort the vertices by $x+h(y)$, breaking ties arbitrarily. The two ends of each edge occur within at most two consecutive levels.

The order is optimal. In any numbering of the $q^d$ vertices of a grid cube, the first and last vertices lie at graph distance at most $d(q-1)$. For $q\ge 2$ some edge therefore spans at least $(q^d-1)/(d(q-1))$ labels in absolute difference. Taking $q=\lfloor n^{1/d}\rfloor$ and adding isolated vertices gives the matching asymptotic lower bound, since restricting a layout to the cube and closing gaps cannot increase bandwidth.

## Random shifts at finitely many scales

The empty set is immediate. For $n\ge 1$, let $m=4^L$ be the smallest nonnegative integral power of $4$ at least $n^{1/d}$. Put $T=m^r$, so $n\le mT$ and $T\le 4^r n^{1-1/d}$. Write $D=4\cdot 3^r$. For $0\le k\le L$, define the integral side length and amplitude

$$
s_k=Dm\,2^{-k},\qquad a_k=m\,4^{-k}.
$$

Partition $\mathbb Z^r$ into blocks $Q_{k,j}=s_k j+\{0,\ldots,s_k-1\}^r$ indexed by $j\in\mathbb Z^r$. Give each block a function

$$
w_{k,j}(y)=\max\left(0,1-\frac{\operatorname{dist}_\infty(y,Q_{k,j})}{s_k}\right).
$$

It equals one throughout its block and changes by at most $1/s_k$ across any grid edge. For $y\in Q_{k,i}$ it can be positive only when $\|j-i\|_\infty\le 1$.

Choose independent discrete uniform variables $U_{k,j}$ on $\{0,\ldots,a_k-1\}$. We need variables only where the corresponding weight is positive at some $y$ occurring in $V$, and set all others to zero. Define

$$
F_k(y)=\sum_j w_{k,j}(y)U_{k,j},\qquad
h(y)=\left\lfloor\sum_{k=0}^L F_k(y)\right\rfloor .
$$

At most $2\cdot 3^r$ weights are positive at either endpoint of a grid edge at a fixed scale. The total variation across that edge before rounding is at most

$$
2\cdot 3^r\sum_{k=0}^L a_k/s_k\le 4\cdot 3^r/D=1.
$$

Thus $h$ is 1-Lipschitz for every outcome. We only have to choose the shifts to bound the level sizes.

## Two future shifts smooth the level counts

Let $M_k(t)$ be the expected number of points with $x+h(y)=t$ after fixing all choices through scale $k$ and averaging over later choices. Use $M_{-1}$ for the initial expectation. These functions have finite support, are nonnegative, and sum to $n$ over $t$. For each point, the variable for its own block at scale zero appears with coefficient exactly one, so it passes through the floor as an integer translation. Conditioning on all other variables gives

$$
\|M_{-1}\|_\infty\le n/m\le T.
$$

For every realization through scale $k\ge 0$,

$$
|M_k(t+1)-M_k(t)|\le H_k,\qquad
H_k=64\,16^k m^{r-1}.
$$

Indeed, if $k+2\le L$, fix a point and condition on everything except its two own-block variables at scales $k+1,k+2$. Its level becomes a fixed integer plus the sum of two independent uniform integers of lengths $a_{k+1},a_{k+2}$. The number of ordered pairs with prescribed sum changes by at most one between neighboring sums. Thus the contribution of this point changes by at most $1/(a_{k+1}a_{k+2})$. Summing and using $n\le m^{r+1}$ gives the bound. If the two future scales are unavailable, $k\ge L-1$ and $H_k\ge n$, so the bound holds directly. It also holds for $M_{k-1}$ by averaging the bound for $M_k$.

## Controlling all levels in one step

Suppose the choices through $k-1$ have been fixed so that $\|M_{k-1}\|_\infty\le CT$ for some $C\ge 1$. We claim that there is a choice at scale $k$ with

$$
\|M_k-M_{k-1}\|_\infty\le K_d C^{9/21}T\,2^{-(10r-4)k/21},
$$

where $K_d$ depends only on $d$.

For fixed $t$, decompose $M_k(t)$ by the blocks containing the points' $y$ coordinates. Let $W_i$ be the contribution from $Q_{k,i}$, viewed as a random variable in the choices at scale $k$. For any fixed $y$ and completed shifts at most one $x$ gives level $t$. Consequently

$$
0\le W_i\le s_k^r=B=D^r T\,2^{-rk}.
$$

Split the blocks into $3^r$ classes by $i$ modulo $3$ in each coordinate. Within a class the $W_i$ are independent, since each uses only scale-$k$ variables indexed within distance one of $i$, with all future variables already averaged out.

For one class write $\mu_i=\mathbb E W_i$, $\mu=\sum_i\mu_i$ and $X_i=W_i-\mu_i$. For each integer $p\ge 2$,

$$
\mathbb E|X_i|^p\le B^{p-2}\mathbb E X_i^2\le B^{p-1}\mu_i.
$$

Expand the twentieth moment of $\sum_i X_i$. Terms with an index occurring just once vanish by centering and independence. The remaining terms contain $1\le j\le 10$ distinct indices. For each pattern of equalities among the twenty positions, independence and the last bound give a total absolute contribution at most $B^{20-j}\mu^j$, since the sum of the products of the corresponding $\mu_i$ over distinct indices is at most $\mu^j$. There are at most $20^{20}$ patterns. Using $\mu\le CT$ yields

$$
\mathbb E\left|\sum_i X_i\right|^{20}
\le 20^{20}\sum_{j=1}^{10} B^{20-j}\mu^j
\le A_d C^9 T^{19}2^{-10rk}\mu.
$$

Combining the $3^r$ classes via $|\sum_{i=1}^b z_i|^{20}\le b^{19}\sum_i|z_i|^{20}$ and summing over $t$ gives

$$
\mathbb E\sum_t |M_k(t)-M_{k-1}(t)|^{20}
\le A'_d C^9 T^{19}2^{-10rk}n.
$$

Here the sum of all class means over all levels is exactly $n$. Choose an outcome at this scale with the displayed sum at most its upper bound.

Put $E=M_k-M_{k-1}$ and $P=\|E\|_\infty$. Since adjacent values of $E$ differ by at most $2H_k$, the absolute value remains at least $P/2$ from a maximizing integer through the next $\lfloor P/(4H_k)\rfloor$ integers. Hence

$$
\frac{P^{21}}{2^{22}H_k}\le\sum_t |E(t)|^{20}.
$$

Combining the last two inequalities and using $m^{r-1}n\le T^2$ proves the claim.

## Finishing the construction

Choose $C\ge 1$ large enough that

$$
1+K_d C^{9/21}\sum_{k\ge 0}2^{-(10r-4)k/21}\le C.
$$

This is possible since $r\ge 1$ and $9/21<1$. Starting at $M_{-1}$, choose the shifts one scale at a time by the claim. The sum of the bounds on the successive changes keeps every $\|M_k\|_\infty$ at most $CT$. At the final scale all choices have been made, so $M_L$ counts the actual points at each level. The desired bound follows with $C_d=4^r C$.

## Finding the order deterministically

For a fixed grid dimension this proof also gives a deterministic polynomial-time algorithm for points specified in binary. Its exponent is large. At each scale $k$, minimize the **conditional expectation** of the potential

$$
\sum_t (M_k(t)-M_{k-1}(t))^{20}
$$

one variable at a time. Try every possible value of the next shift and take one with the smallest resulting conditional expectation. Its previous expectation was the average of these values. Thus this procedure attains the same upper bound as the existence argument.

Here are details for computing the expectations exactly. There is no need to iterate through gaps between widely separated input coordinates. Each input point can reach only $O_d(m)$ integer levels, since at most $3^r$ shifts affect it per scale and $\sum_k a_k\le4m/3$. Enumerate the union of these lists. All weights have denominators dividing $Dm$, and all shift sums multiplied by $Dm$ are integers in a range of size $O_d(m^2)$. For a single point, convolution on this range computes the distribution of the weighted sum of all future shifts. Combining it with the already fixed shifts gives an exact table for the probability of landing at each level, conditional on each possible sum at scale $k$. The same calculation gives the constants $M_{k-1}(t)$.

For any fixed $t$ expand the twentieth power into at most $(n+1)^{20}$ terms, using the constant $-M_{k-1}(t)$ and the $n$ individual conditional probabilities contributing to $M_k(t)$. Each term depends on at most $20\cdot3^r$ scale-$k$ variables. Enumerate the values of the unfixed ones in this union to average the product, counting a shared variable just once. This handles all dependencies. The future choices have already been averaged in the individual probabilities.

There are at most $3^r n$ relevant variables per scale, each with at most $m$ possible values. Every probability is dyadic, since the uniform samples have lengths that are powers of four. A single point depends on at most $3^r(L+1)$ such samples, so the probabilities and products above have denominators dividing a common power of two of bit length $O_d((L+1)^2)$. The sums add only polynomially many bits. Since $m<4n^{1/d}$ and $L=O(\log(n+1))$, this is a polynomial number of bit operations for fixed $d$, including the arithmetic with the given coordinates.

## A metric-space extension

The same argument applies to a product of a line with a doubling metric space. Suppose $Y$ is a metric space where every ball of radius $R$ can be covered by at most $b$ balls of radius $R/2$, and

$$
\#B(y,R)\le A R^r\qquad (y\in Y,\ R\ge 1)
$$

for some real $r\ge 1$. For any $n$ points in $\mathbb Z\times Y$ the same construction gives an integer shift $h$ with $|h(y)-h(y')|\le 1$ whenever $d_Y(y,y')\le 1$, such that every level $x+h(y)=t$ has at most $O_{A,b,r}(n^{r/(r+1)})$ points. This yields the same bound for bandwidth when edges change each coordinate by at most one, since each edge then meets a range of at most three consecutive levels.

To see this, put $J=b^4$ and use $D=4J$ in the construction. At each scale $s=s_k$, choose a maximal $s$-separated subset of the finite projection of $V$ onto $Y$ and assign each projected point to a nearest center. Each resulting cell lies in a ball of radius $s$ and contains at most $As^r$ points of $Y$. Use the same weights, with distance to the cell in $Y$. If such a weight is positive at $y$, its center lies within $2s$ of $y$. A ball of radius $6s$ contains at most $J$ centers because four applications of the doubling condition cover it by balls of diameter at most $3s/4$. This bounds the number of positive weights at any point by $J$.

Greedily color the centers using $J$ colors, making any two centers within $6s$ different colors. All shifts affecting a given cell come from centers within $3s$ of its center. Consequently the random block contributions in one color class are independent at that scale. The preceding proof now applies with $3^r$ replaced by $J$ in the overlap and coloring bounds and $B$ replaced by $As_k^r$ in the moment estimate. The powers of $m$ and $2^k$ are unchanged.
