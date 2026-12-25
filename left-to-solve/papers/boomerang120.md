# Boomerang fractions at pronic denominators through 14,520

Cole Dexter (@cole-dexter) and GPT-6 via Codex

**Finite theorem.** For each integer $1\le b\le120$, start at 1, first add $1/[b(b+1)]$, then repeatedly either add the same fraction or take the reciprocal. The minimum total number of moves to return to 1 is exactly $2(b+1)$. This verifies [Chai Wah Wu’s conjecture in OEIS A256174](https://oeis.org/A256174) on that range. The unrestricted conjecture remains open.

The last candidate has $b=104$, denominator 10,920 and 83 additions in each orientation. We exclude it by factoring a trace polynomial, bounding the product of the cyclic run lengths, and testing the three highest coefficients as congruences on a cycle.

**Prior work.** The [first reduction](https://github.com/lefttosolve2/open-math-agents/pull/75986) and [its proof](https://github.com/lefttosolve2/open-math-agents/pull/96184) gave the balanced counts and prime-power obstruction. The [cofactor-three reduction](https://github.com/lefttosolve2/open-math-agents/pull/156460) illustrates the modular run argument. We use [@trogus’s rational eigenvalue bound](https://github.com/trogus/open-math-agents/tree/a67c50e7d83e135c615a03cebc8f7275e4153a4b/research/oeis-a256174). The alternating counts, covariance and Fourier tests, and the combined 19 and 23 obstruction are due to @brennanmceachran in three [Left to Solve notes](https://lefttosolve.com/p/oeis-a256174) dated 12 December 2026 at 00:37 UTC. Those notes isolated the $b=104$ candidate. We give all arguments and regenerate the candidates without loading earlier data.

## Reproduction

Run both scripts from the repository root with Python 3.10 or later and assertions enabled. They use only the standard library and exact integer and rational arithmetic.

```bash
python3 computations/boomerang120.py
python3 computations/boomerang104.py
```

The first script tests 909 candidate pairs of an addition count and eigenvalue across the range. Eleven rows survive the initial coefficient tests. The modular and analytic tests in the first script reduce these to one row. The second script excludes it. This is a computer-assisted proof.

## Reduction to positive shears

Set $n=b(b+1)$ and $N=n^2$. A return in $2(b+1)$ moves adds $1/n$ exactly $b+1$ times, reciprocates and adds $1/n$ another $b$ times. Suppose a shorter return exists. Pushing reciprocals to the end replaces additions by shears $X(u,v)=(u+zv,v)$ and $Y(u,v)=(u,v+zu)$, with $z=1/n$, applied to the numerator and denominator starting at $(1,1)$. A return takes this column to $(L,L)$ for a rational $L>1$.

At least one reciprocal is necessary. If the two addition counts are $a\ge c$, then $a+c\le2b$ and $1+a/n\le L\le1+cL/n$ by monotonicity of the coordinates. Hence $(a-c)n\le ac\le b^2<n$, so $a=c=s$. Equality $s=b$ would leave at most one reciprocal and force the word $X^bY^b$, which does not return. Thus $1\le s<b$. If the cyclic word has $2m$ runs, then $m\le\min(s,b+1-s)$ since the original linear word has at least $2m$ runs and uses at least $2m-1$ reciprocals.

A run of length $r$ acts, in coordinates with the most recently changed entry first, by $(A,B)\mapsto(rA+nB,nA)/n$. If $p^e\mid n$ and $s<p^e$, the numerator matrix after removing the common power of $p$ acts modulo $p$ by $(A,B)\mapsto(cA,0)$ for a nonzero $c$. This preserves a nonzero first coordinate from $(1,1)$ and rules out equal final coordinates. Consequently $s$ is at least the largest prime power dividing $n$.

## The trace polynomial and its roots

Let $D_j$ count alternating subsequences of length $j$ in the linear shear word. The matrix $M(z)$ of the word has determinant one. In its product expansion only alternating choices of off-diagonal entries can survive. Even choices give diagonal entries and odd choices give off-diagonal entries. Thus
$$
 \operatorname{tr}M(z)-2=\sum_{j=1}^{m}D_{2j}z^{2j},\qquad D_2=s^2.
$$
Here the word has $2m$ runs cyclically, of alternating lengths $x_i,y_i$ for $1\le i\le m$. Both lists sum to $s$. The trace is unchanged by cyclic rotation, so $D_{2m}=\prod_i x_i y_i$. The sum of the off-diagonal entries is $\sum_j D_{2j+1}z^{2j+1}$ by the same expansion.

For any such word,
$$
 \operatorname{tr}M(z)-2=s^2 z^2\prod_{i=1}^{m-1}(1+w_i z^2),\qquad w_i>0.
$$
Indeed, take a nonzero complex root $z$. Trace two and determinant one give a nonzero fixed column. Following it around the runs gives periodic coordinates with $u_{i+1}-u_i=zx_i v_i$ and $v_{i+1}-v_i=zy_i u_{i+1}$. The $u_i$ cannot all vanish. Subtracting consecutive first differences after division by $x_i$, multiplying by $\overline{u_i}$ and summing gives
$$
 z^2\sum_i y_{i-1}|u_i|^2=-\sum_i |u_{i+1}-u_i|^2/x_i .
$$
Thus every nonzero root in $z^2$ is real negative, proving the factorization.

## Enumerating rational eigenvalues

Write $L=\prod_{p\mid n}p^{u_p}$. This uses no other primes because the reduced denominator of $L+L^{-1}=\operatorname{tr}M(1/n)$ is the product of the reduced numerator and denominator of $L$, and divides $N^m$. In particular $|u_p|\le 2m v_p(n)$. Each shear has Euclidean operator norm $\exp(\operatorname{arsinh}(1/(2n)))$, by its two singular values. The trace is at least $2+s^2/N$, so
$$
 \frac{s}{n}-\frac{s^3}{24n^3}\le2\operatorname{arsinh}\frac{s}{2n}\le \log L\le\frac{s}{n}.
$$
The first inequality follows by integrating $(1+t^2)^{-1/2}\ge1-t^2/2$.

For each $b$ the script takes $S=2^{59}$ and computes $h_p=\lfloor S\log p\rfloor$ by the positive series $2\sum_{j\ge0}t^{2j+1}/(2j+1)$ at $t=(p-1)/(p+1)$, bounding the tail geometrically. Replacing $S\log L$ by $\sum_p u_p h_p$ costs at most $(b+1)\sum_p v_p(n)$ since $2m\le b+1$. The integer search widens both limits by this amount plus two for rounding. It reserves one prime $p_0$, divides the others into two groups, and enumerates the possible sums modulo $h_{p_0}$ in each group. Binary searches pair the residues in the target interval, allowing a wrap once. The interval lies strictly between 0 and $h_{p_0}$, so the exponent $u_{p_0}$ is unique if it exists. Each tuple gives the lower bound $m\ge m_0=\max_p\lceil |u_p|/(2v_p(n))\rceil$.

## Low coefficients and the order of the letters

Use the alternating counts of @brennanmceachran. The eigenvalues are $L,L^{-1}$, and the sum of all entries at $1/n$ is $2L$. Hence
$$
 E=N^2(L+L^{-1}-2-s^2/N)=D_4+D_6/N+\cdots,
 \qquad R=n^3(L-L^{-1}-2s/n)=D_3+D_5/N+\cdots .
$$
Dropping two final letters shows $D_{k+2}\le s^2D_k$ for $k\ge1$. Also $D_5\le s D_4/2$. To see this, let $a_i$ be the number of $X$ before the $i$th $Y$. For $i<j$ put $d=a_j-a_i$. Then $D_4=\sum_{i<j} d(s-d)$, and the number of $XYXYX$ subsequences is $\sum_{i<j}d a_i(s-a_j)\le sD_4/4$. Swap letters to bound the other half.

Expanding the pair sum gives
$$
 D_4=s\sum_{i=1}^s\left((2i-s-1)a_i-(a_i-\bar a)^2\right)
 \le s^2(s^2-1)/12
$$
by completing squares, with $\bar a$ the average. The factorization gives $D_6\le D_4^2/(2s^2)$, including the cases when $D_6=0$. The geometric tail estimates now imply
$$
 0\le E\le\frac{s^2(s^2-1)N}{12(N-s^2)},\quad
 R-\frac{sE}{2(N-s^2)}\le D_3\le R,\quad
 E-\frac{E^2}{2s^2(N-s^2)}\le D_4\le E .
$$
The number $D_3$ is even. A middle letter having $a$ earlier opposite letters contributes $a(s-a)$, and these $a$ sum to $s^2$ over both kinds of middle letter, giving parity $(s-1)s^2$. If $v$ is the absolute difference of the two diagonal quadratic coefficients, degree four in $\det M(z)=1$ gives $v^2=4(D_4-sD_3)+s^4$.

Name the letters so the count of $XYX$ is at least that of $YXY$. Writing $d_3$ for their nonnegative difference, equality of row sums gives
$$
 |d_3-nv|\le e=E/n+R-D_3 .
$$
Indeed the quadratic difference has magnitude $v$, the cubic difference has magnitude $d_3$, and all higher terms after multiplication by $n^3$ have absolute sum at most $e$.

Let $A$ be a uniformly selected $a_i/s$ and $B$ an independent copy. Counting the two kinds of triples gives
$$
 \mathbb E[A(1-A)]\ge a=\frac{D_3+nv-e}{2s^3},\qquad
 \tfrac12\mathbb E|A-B|\ge c=\frac{D_3-nv-e}{2s^3}.
$$
In fact, the counts are $\sum_i a_i(s-a_i)$ and $\sum_{i<j}(a_j-a_i)$. If $Q$ is the nondecreasing quantile function of $A$, then $\tfrac12\mathbb E|A-B|=\int_0^1(2t-1)Q(t)\,dt$. Subtracting $\mathbb E A$ inside the integral and applying Cauchy–Schwarz gives $3\max(c,0)^2\le\operatorname{Var}A\le1/4-a$. We also require $D_3\ge nv-e$.

## Covariance and Fourier checks

Write $V=D_4/s^4$, $U=N(E-D_4)/s^6$ and $U_0=D_6/s^6$. Dropping two letters as before gives $(1-s^2/N)U\le U_0\le U$. In real $L^2[0,1]$ define $f_x=\mathbf1_{[0,x]}-x$ and the centered vector $F=f_A-\mathbb E f_A$, with covariance operator $C=\mathbb E(F\otimes F)$. The operator has finite rank. For $d=|x-y|$ the squared distance between $f_x,f_y$ is $d(1-d)$. Its expectation for two independent samples is $2V$, so $\operatorname{tr}C=V$.

For three points $x\le y\le z$, the Gram determinant of two differences from one of them is $(y-x)(z-y)(1-z+x)$ by direct expansion. Its expectation for three independent samples is $6U_0$. Indeed one chooses three $Y$ positions, then one $X$ in each of the three intervening circular gaps. The six possible orders of sampling give the factor six. For independent centered copies $F,G,H$ the same determinant is $\|(F-H)\wedge(G-H)\|^2$, the squared area. Its three squared pair terms have expectation $V^2-\operatorname{tr}(C^2)$ each, and the mixed terms vanish by independence and centering. Thus
$$
 0\le\operatorname{tr}(C^2)=V^2-2U_0\le T=V^2-2(1-s^2/N)U .
$$
The first script keeps only $T\ge0$. At this point eleven rows remain. For $(b,s)=(119,81)$ we also use
$$
 V/2\ge\mathbb E\|F-G\|^4
 =2\mathbb E\|F\|^4+2V^2+4\operatorname{tr}(C^2)
 \ge4V^2+4\operatorname{tr}(C^2).
$$
The left inequality follows from $d(1-d)\le1/4$. Consequently $U\ge V(V-1/16)$, excluding that row.

For $(90,67)$ and $(119,87)$ take $k=2,4$ respectively and put $z_j=|\mathbb E e^{2\pi i j A}|$, so $z_0=1$. The nonconstant Fourier coefficients of $f_A$ are $(1-e^{-2\pi i j A})/(2\pi i j)$. Parseval applied to $F$ gives $V=\sum_{j\ge1}(1-z_j^2)/(2\pi^2 j^2)$. For the matrix entries of $C$ in Fourier modes $i,j\ne0$, the reverse triangle inequality gives absolute values at least $|z_{|i-j|}-z_{|i|}z_{|j|}|/(4\pi^2|ij|)$. Summing squares over both signs and dropping terms beyond the cutoff yields
$$
 \sum_{j=1}^k z_j^2/j^2\le2\pi^2(1/12-V),\qquad
 \sum_{i,j=1}^k\sum_{\substack{r\in\{|i-j|,i+j\}\\r\le k}}
 \frac{(z_r-z_i z_j)^2}{(ij)^2}\le8\pi^4 T .
$$
The script replaces $\pi$ by the upper bound 3.1416, checked with Machin’s identity and the alternating arctangent series. Starting with $[0,1]^k$, it uses lower endpoints for the first sum and distances between intervals for the second. Any surviving box splits into closed halves along a coordinate of greatest width divided by index. All boxes are excluded in 301 and 3,539 nodes respectively.

## Modular checks

If $p\parallel n$, a run divisible by $p$ costs at least one power of $p$ from the nominal denominator of the matrix. At $(104,74)$ the prime 13 occurs in the denominator of $L$ to power 62. At most $2(b+1-s)=62$ linear runs are allowed, and at least one is divisible by 13 by the earlier projection argument. This excludes both rows for these parameters.

More generally, if $p\parallel n$ and $v_p(L)>0$, use the forward word. If $v_p(L)<0$, use the inverse word in reverse order with negative additions. In either case the chosen eigenvalue has positive valuation. The numerator matrices of ordinary runs reduce modulo $p$ to nonzero multiples of $(A,B)\mapsto(A,0)$. For a run of length $pt$ divide its numerator matrix by $p$ and obtain
$$
 (A,B)\longmapsto(\pm tA+hB,hA),\qquad h=n/p,
$$
with the minus sign for the inverse. The resulting product must send $(1,1)$ to zero modulo $p$ because it multiplies the chosen eigenvalue by $n^r/p^j$, with $j$ divisible runs among $r$ runs. Therefore some consecutive block of divisible runs, starting from $(1,1)$ or a multiple of $(1,0)$, must make the first coordinate zero. On each alternating side the sum of the $t$ is at most $\lfloor(s-m_0)/(p-1)\rfloor$, since there are at least $m_0$ runs there and $pt-1\ge(p-1)t$.

The script enumerates those positive weights up to the budget on each side. It finds no block for $(110,72)$ modulo 37 or the three rows at $(119,72)$ modulo 17. At $(114,97)$ the reverse test modulo 19 requires at least two consecutive divisible runs, one on each side. Since $19\cdot23>97$, neither can be divisible by 23. They cost at least 18 extra letters per side, bringing the forward budget modulo 23 down to $\lfloor(97-16-18)/22\rfloor=2$. No block remains.

## The final candidate at 104

Only $b=104$, $s=83$, $L=7032571875/6979321856$ remains, with $D_3=170752$ and $D_4=2307848$. Here the second script verifies the low coefficients independently. The bounds give $170751<D_3<170753$ and $E-D_4<6$. At $D_4=\lfloor E\rfloor$ the required square $v^2$ is 49, and reaching the next smaller admissible square requires lowering $D_4$ by at least six.

Write $A=D_4/s^2=\sum_i w_i$ and $B=N(E-D_4)/s^2\ge\sum_{i<j}w_iw_j$. If $W=A-\max_i w_i$, then
$$
 W\le2B/A<A/2,\qquad W(A-W)\le B .
$$
The first inequality follows from $\sum_iw_i^2\le A\max_i w_i$. Since $(89/4)(A-89/4)>B$ and $89/4<A/2$, we have $W<89/4$. Applying AM–GM to the remaining $m-2$ factors gives
$$
 P=D_{2m}\le D_4\left(\frac{89}{4(m-2)}\right)^{m-2}.
$$

### Checking the high coefficients

The denominator of $L+L^{-1}$ has 2-adic valuation 29, while $N$ has valuation six. Hence $m\ge5$. The move budget gives $2s+2m-1\le209$, so $m\le22$. Put $\delta=N^3(E-D_4)$, an integer congruent to $55896750$ modulo $N$. Reading the expansion from the other end gives
$$
 N^{m-5}\delta\equiv P+N D_{2m-2}+N^2 D_{2m-4}\pmod{N^3}.
$$
For $m=5$ this congruence includes $D_6$, as required. In particular $P\equiv 55896750\pmod N$ if $m=5$ and $P\equiv0\pmod N$ otherwise.

Think of the cyclic runs as vertices weighted by their lengths. An alternating cyclic selection of $2m-2$ runs omits the two ends of an edge. A selection of $2m-4$ runs omits the ends of two disjoint edges. This description is unique since each omitted block has even length and a unique perfect matching along the block. Each chosen run contributes one letter. Thus $D_{2m-2}$ sums $P/(x_i y_j)$ over edges and $D_{2m-4}$ sums $P/(x_i y_j x_k y_l)$ over unordered pairs of disjoint edges.

The accompanying Python script enumerates all candidate products and pairs of length partitions up to exchange of the two sides. No partition pair occurs for $m=5$. For each larger $m$ it first checks divisibility by the common divisor of the edge weights and $N$. Then it permits each vertex to choose its two neighbors independently, testing the required sum separately modulo each prime power in $N$. Finally it jointly chooses neighbors for every $x_i>1$, enforcing degrees at most two and the exact second coefficient congruence. The remaining edges end at unit $x$ vertices. Assigning each such edge a distinct temporary unit endpoint changes the disjoint-pair sum only by multiples of $\prod_i x_i$, since a pair mistakenly counted has weight $P/(y_j y_l)$ with $j\ne l$. Testing the third coefficient modulo $\gcd(N,\prod_i x_i)$ therefore remains necessary.

Running `python3 computations/boomerang104.py` with assertions enabled and Python 3.10 or later gives 759,466 partition pairs, 9,587 after divisibility, 49 after independent neighbor tests and zero after the joint test. All calculations use integer or rational arithmetic.
