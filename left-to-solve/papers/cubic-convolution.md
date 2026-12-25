# A sharp cubic convolution bound for monotone profiles and a general bound of 2.0094

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this research note and its code.

This is a partial result on [Sai Peng, Problem 3.4](https://arxiv.org/abs/2606.27606v2). We use written proofs with exact integer computations. **The sharp constant 2 holds whenever $kx_k$ is nonincreasing.** This includes finite cutoffs, infinite sequences with finite norms and dilations onto arbitrary arithmetic progressions of the form $q,2q,\ldots$. The final section proves the monotone estimate using an exact computation. We first give a general bound, then successively stronger arguments for monotone profiles. The question of the sharp constant for unrestricted supports remains open here.

For a finitely supported sequence of nonnegative real numbers on the positive integers, put $S=\{n:x_n>0\}$ and

$$
A=\sum_n x_n,\qquad E_3=\sum_n n^3x_n^2,\qquad
C=\sum_{a,b\ge1}(a+b)(a^2+ab+b^2)x_a x_b x_{a+b}.
$$

**Theorem.** We have $C\le 2.0094\, A E_3$. The conjectured inequality $C\le 2 A E_3$ holds if either of the following conditions holds.

1. There is no 28-term arithmetic progression in $S$ whose positive common difference belongs to $S$.
2. The cardinality of $S$ is at most 28.

All these bounds are strict for nonzero finitely supported sequences. In particular, a finite counterexample needs at least 29 active frequencies, and one active frequency must be the step of a full 28-term progression of active frequencies. The non-strict estimates extend by truncation to nonnegative sequences with $A$ and $E_3$ finite, under the respective hypotheses.

## Assigning weights to the two orders of a pair

Write $y_n=n^{3/2}x_n$. For $0<s\le1$ set

$$
H(s)=\frac{1+s+s^2}{\sqrt{1+s}},\qquad
D(s)=
\begin{cases}
1.89 & 0<s\le 0.1,\\
1.85 & 0.1<s\le 0.2,\\
1.75 & 0.2<s\le 0.4,\\
1.68 & 0.4<s\le 1.
\end{cases}
$$

Use the following asymmetric weight for each ordered pair, with $t=b/a$.

$$
w(t)=
\begin{cases}
D(t) & 0<t\le1,\\
H(1/t)-D(1/t)t^{-3/2} & t>1.
\end{cases}
$$

It satisfies

$$
w(b/a)b^{3/2}+w(a/b)a^{3/2}
\ \ge\ \frac{a^2+ab+b^2}{\sqrt{a+b}}.
$$

For $a<b$ the two terms containing $D(a/b)$ cancel, giving equality. The other ordering follows by symmetry. For $a=b$ we use $2D(1)\ge3/\sqrt2$. Multiplying by $(a+b)^{3/2}x_ax_bx_{a+b}$ and summing over ordered pairs gives

$$
C\le 2\sum_{a\in S}x_a\sum_{b\ge1}w(b/a)y_b y_{b+a}.
$$

Fix $a\in S$. Partition $S$ into maximal runs $b,b+a,\ldots,b+(m-1)a$ with no gaps. Each nonzero product in the inner sum joins adjacent terms of one run. Write $t=b/a$ for its starting ratio and $v_j=y_{b+ja}$. We will verify

$$
2\sum_{j=0}^{m-2}w(t+j)v_jv_{j+1}
 <\lambda\sum_{j=0}^{m-1}v_j^2
$$

for $\lambda=2.0094$ without restriction, and for $\lambda=2$ if $m\le27$ or if $m=28$ and $t=1$. These cases suffice. If a run of length 28 fills a support of size 28, then $a$ lies in the run. Since $b>0$, the equality $a=b+ja$ with $j\ge0$ forces $j=0$ and $b=a$. Summing the run estimates over the partition and then over $a$ gives the theorem.

## Checking the run estimate

Put $U=10^7$ and $B=64$. An integer $X_l$ bounds $U w(t)$ from above whenever $l/B<t\le(l+1)/B$, for integers $l\ge0$. For $l<B$ use $U D(l/B+)$, the right limit, since $D$ is nonincreasing. For $l\ge B$ take

$$
X_l=1+\left\lfloor U H(B/l)\right\rfloor
-\left\lfloor U D(B/l)\left(\frac{B}{l+1}\right)^{3/2}\right\rfloor .
$$

Indeed $B/(l+1)\le1/t<B/l$, and $H$ is increasing since $2(1+s)^{3/2}H'(s)=1+5s+3s^2$. We use the largest argument for the positive term and lower bounds for both factors of the subtracted term. Each square root of a nonnegative rational is floored exactly by first flooring the radicand and then taking its integer square root.

Given upper bounds $X_j'$ for the successive scaled weights, form the symmetric tridiagonal matrix with diagonal $L=U\lambda$ and adjacent entries $-X_j'$. Positive definiteness suffices, since the $v_j$ are positive. Starting at $p_0=L$, compute

$$
p_{j+1}=L-\left\lceil\frac{(X_j')^2}{p_j}\right\rceil .
$$

If every $p_j>0$, each is a lower bound on the corresponding elimination pivot. The unrounded recurrence is increasing in its positive denominator. Thus the matrix is positive definite by symmetric elimination. Shorter runs use leading principal submatrices.

For $t\ge128$ we have $U w(t)\le U H(1/128)\le 10047000=:T$. The last comparison is checked by squaring. Here are the finite checks needed for each diagonal.

- **Unrestricted runs.** Prepend zero entries in the same residue class to bring the initial ratio into $(0,1]$. This preserves both sides of the run estimate and leaves the vector nonnegative and nonzero. For each $0\le l<B$ use the first 128 bounds $X_{l+jB}$, $0\le j<128$. Every pivot is positive. The smallest final lower bound is 10641156, greater than $T$. All subsequent edges have upper bound $T$. Since $L=2T$, a pivot at least $T$ remains at least $T$ forever.
- **Up to 27 terms.** With $L=2U$, use 26 edges for each of the $128B=8192$ starting intervals in $(0,128]$. As before, successive indices increase by $B$. Every pivot is positive and the smallest final lower bound is 3524914. Beyond 128 the constant list of 26 bounds $T$ gives a final lower bound of 8339326 with all preceding pivots positive.
- **28 terms starting at the step.** For $t=1$ with $L=2U$, the 27 bounds $X_{jB-1}$ for $1\le j\le27$ give a final lower bound of 8573457 with all preceding pivots positive.

The [verification script](../computations/convolution_bounds.py) checks every positivity condition and prints the [recorded values](../verification/convolution-bounds.txt). Run it from the repository root with Python 3.9 or later.

```sh
python3 computations/convolution_bounds.py
```

## A sufficient condition from geometric interpolation

For this section only write $y_n=nx_n$ in place of the earlier normalization. Let $x_n\ge0$ for $n\ge1$, $A=\sum_n x_n$ and $E_3=\sum_n n^3 x_n^2$, with $A,E_3<\infty$. Suppose $y_n$ is nonincreasing and the piecewise linear interpolation of $(\log n,\log y_n)$ on its positive support is concave. Then Peng's sharp inequality holds. This includes $x_n=n^{-p}$ up to any cutoff for $p\ge1$, and permits multiplication by any positive nonincreasing taper whose logarithm is concave in $\log n$.

By exchanging $a$ and $b$ in half the summands, the cubic equals
$$
C=\sum_{a\ge1}x_a\sum_{b\ge1}(2b+a)y_b y_{b+a}.
$$
We prove the inner sum is at most $2E_3$ for each $a$.

Set $r_b=\sqrt{b(b+a)}$, $j=\lfloor r_b\rfloor$ and $\theta=\log(r_b/j)/\log((j+1)/j)$. The logarithmic midpoint of $b,b+a$ is $\log r_b$. Concavity and the weighted arithmetic-geometric mean inequality give
$$
y_b y_{b+a}\le y_j^{2(1-\theta)} y_{j+1}^{2\theta}
\le (1-\theta)y_j^2+\theta y_{j+1}^2
$$
when $y_{b+a}>0$. The bound by the final expression is automatic otherwise.

Send mass $2b+a$ to $j,j+1$ in proportions $1-\theta,\theta$, and denote the resulting mass at $n$ by $m_n$. We claim
$$
\sum_{n\le N}m_n\le N(N+1).
$$
Let $b$ be the first index with $r_b>N$. The earlier indices contribute exactly $(b-1)(b+a)$. If $r_b\ge N+1$ this is the entire contribution, bounded by $N^2+N$ since $r_{b-1}^2\le N^2$ and $b-1\le N$, using $r_0=0$.

Otherwise set $r=r_b$. The map $u\mapsto\sqrt{u(u+a)}$ has derivative greater than one for $u>0$, so later indices contribute nothing. Here $j=N$, $b\le N$, and $\theta\ge r-N$ by concavity of the logarithm. As $2b+a\ge 2r$, the total contribution is
$$
(b-1)(b+a)+(2b+a)(1-\theta)
= r^2+b-(2b+a)\theta
\le N^2-(r-N)^2+b\le N(N+1).
$$
This proves the claim. Summation by parts against the nonincreasing sequence $y_n^2$ now gives
$$
\sum_{b\ge1}(2b+a)y_b y_{b+a}\le \sum_n m_n y_n^2
\le \sum_n 2n y_n^2=2E_3.
$$
For infinite support the same comparison holds for every finite partial sum of the transported masses and then passes to the limit. Summing against $x_a$ completes the proof.

### Delayed supports

The pointwise estimate in $a$ also covers an arbitrary initial gap. Suppose $y_n=0$ for $1\le n\le m$ and the shifted sequence $z_n=y_{m+n}$ satisfies the preceding monotonicity and concavity conditions. Then
$$
\sum_{b\ge1}(2b+a)y_b y_{b+a}
=\sum_{n\ge1}(2n+a)z_n z_{n+a}+2m\sum_{n\ge1}z_n z_{n+a}
\le\sum_{n\ge1}2(n+m)z_n^2
$$
by the proved estimate and Cauchy–Schwarz. In particular any lower and upper cutoffs are allowed for $x_n=n^{-p}$, $p\ge1$. Indeed $\log z_n=(1-p)\log(m+n)$ is concave in $\log n$ since $t\mapsto\log(m+e^t)$ is convex.

## Reduction of the monotone problem to the continuum

Set $y_k=kx_k$ and suppose $y$ is nonnegative, nonincreasing and finitely supported. Extend it to $Y(t)=y_{\lceil t\rceil}$ for $t>0$. The following comparison cancels the singularity at zero **before** integration.

$$
\begin{aligned}
D_{\rm disc}(y)
&=\sum_{k\ge1}\frac{y_k}{k}
   \left(2\sum_{b\ge1}b y_b^2-\sum_{b\ge1}(2b+k)y_b y_{b+k}\right)\\
&\ge D_{\rm cont}(Y)
=\int_0^\infty\frac{Y(s)}s
 \left(2\int_0^\infty tY(t)^2\,dt
 -\int_0^\infty(2t+s)Y(t)Y(t+s)\,dt\right)ds .
\end{aligned}
$$

The left side equals $2AE_3-C$ by symmetry. Thus the sharp conjecture restricted to nonincreasing $kx_k$ follows from the continuum inequality for decreasing step functions. Conversely, validity on every such sequence implies validity on every nonnegative nonincreasing step function with finitely many finite positive cutoffs.

### Cellwise comparison

Write $y_k=\sum_{m\ge k}\lambda_m$, where $\lambda_m=y_m-y_{m+1}\ge0$. Then $Y(t)=\sum_m\lambda_m 1_{(0,m]}(t)$. Polarize the two inner factors, averaging the two orders of their cutoffs. For cutoffs $0<m\le n$ put

$$
u(s)=\min(m,(n-s)_+),\qquad v(s)=(m-s)_+ .
$$

The continuous polarized inner expression and its discrete counterpart are

$$
d(s)=m^2-\tfrac12[u(s)(u(s)+s)+m v(s)],\qquad
D(k)=d(k)+m-\tfrac12[u(k)+v(k)] .
$$

Indeed the overlapping interval has length $u(s)$ in one order, $v(s)$ in the other. The sum of $2b+k$ for positive integers $b\le u$ is $u(u+k+1)$, compared with the integral $u(u+k)$. Since $v(s)(v(s)+s)=m v(s)$ this gives the formulas.

For $k-1<s\le k$ and integral $m,n$, we claim $d(s)/s\le D(k)/k$.

* Up to $m$, the quotient $d(s)/s$ is $(m+n)(s-(n-m))_+/(2s)$, hence nondecreasing.
* For $m<s\le n$, the quotient is $(m^2/s-m)/2$ if $s\le n-m$ and $(m^2-n^2/2)/s+n/2$ otherwise. Its derivative wherever defined is at least $-m^2/(2s^2)$. By continuity the decrease over this cell is at most $m^2/(2k(k-1))\le m/(2k)$, while $(D(k)-d(k))/k\ge m/(2k)$.
* Beyond $n$, the quotient is $m^2/s$, so the decrease is at most $m^2/(k(k-1))\le m/k=(D(k)-d(k))/k$.

All breakpoints are integers. Multiplying by the outer $Y(s)=y_k$, integrating on each cell and summing the polarized coefficients proves the comparison. In particular every integral exists, since $d(s)/s$ is bounded at zero.

### Converse and sign of the mixed terms

For arbitrary positive cutoff lengths $m,n,p$, scale them to $\lfloor Nm\rfloor,\lfloor Nn\rfloor,\lfloor Np\rfloor$. After division by $N^2$, each discrete coefficient converges to $\int_0^p d(s)/s\,ds$. Indeed the correction is bounded by $\lfloor Nm\rfloor\sum_{k\le Np}1/k=O(N\log N)$ for $m\le n$. The main term is a right Riemann sum by homogeneity of $d$. Rounded cutoffs converge, the displayed formulas are continuous for $s>0$, and their quotients are uniformly bounded near zero. This gives the converse for any finite linear combination with nonnegative coefficients.

The equivalence does not give termwise positivity. For $p\ge m+n$ with $m\le n$, the sum of the three continuous coefficients obtained by taking each cutoff in turn as the outer one is

$$
\frac12\left(3m^2-mn+2m^2\log(p/m)
 -(n^2-m^2)\log(n/(n-m))\right)
$$

with the last product interpreted continuously at $n=m$. This follows by integrating the cell formulas. For $(m,n,p)=(1,5,6)$ it is negative. Thus an argument based only on nonnegativity of each mixed coefficient would fail. We instead combine the contributions via a square identity.

## A preliminary proof under two monotonicity hypotheses

**Theorem.** Suppose $x_k\ge0$ vanishes after an arbitrary cutoff $N$. If $kx_k$ is nonincreasing and $k^2 x_k$ is nondecreasing on $1\le k\le N$, then $C\le2AE_3$. No concavity condition is required. This is a finite-cutoff result. A nonzero infinite sequence satisfying the two hypotheses everywhere would have divergent $E_3$.

For example, one can set $x_k=1/(k\min(k,M))$ up to the cutoff. For $1<M<N$ this switches from decay like $k^{-2}$ to decay like $k^{-1}$, in the opposite direction to the concavity hypothesis used above.

The two hypotheses allow arbitrary changes between the local slopes of the power laws $k^{-1}$ and $k^{-2}$. For the step function $Y$ above they imply

$$
Y(rt)\le Y(t),\qquad Y((r-1)t)\ge r^{-1}Y(t)
\quad(r>1,\quad 0<t\le N,\quad (r-1)t\le N).
$$

Indeed $\lceil(r-1)t\rceil\le r\lceil t\rceil$, and for $r<2$ the first monotonicity already gives the second bound.

### An exact square identity for any nonincreasing profile

This identity holds for every nonnegative decreasing step profile from the continuum comparison. It does not require monotonicity of $k^2 x_k$. Put $Z(x)=e^{2x/3}Y(e^x)$. For $u\in\mathbb R$ write $r=e^u$ and set

$$
K(u)=r^{-2/3}\left[2-\frac{1+r/2}{(1+r)^{2/3}}
-\mathbf 1_{r<1}\frac{1-r/2}{(1-r)^{2/3}}\right],
$$

where the last term is taken as zero for $r\ge1$. For $u>0$ define

$$
A_u=\frac{2K(u)+K(-u)}3,\quad
B_u=\frac{K(u)+2K(-u)}3,\quad
R_u=\frac{(r+1)r^{1/3}}{2(r-1)^{5/3}} .
$$

With $z=Z(x),\,w=Z(x+u),\,v=Z(x+\log(r-1))$, the continuum deficit has the form

$$
D_{\rm cont}(Y)=
\int_{\mathbb R}\int_0^\infty
(z-w)^2\left[R_u v-A_u z-B_u w\right]\,du\,dx. \tag{1}
$$

To derive it, denote the two original integration variables by $a,b>0$ and put $c=b+a$. Split
$Y(b)Y(c)=(bc)^{-2/3}Z(\log b)Z(\log c)$
using $2zw=z^2+w^2-(z-w)^2$. The square term gives the term with $R_u$ by $x=\log b,\ u=\log(c/b)$. For the remaining terms use $x=\log t$ for the squared variable $t$ (either $b$ or $c$) and $u=\log(a/t)$. Combining the coefficients gives
$\int_{\mathbb R}\int_{\mathbb R} K(u)Z(x)^2 Z(x+u)\,du\,dx$.
As $r$ tends to zero, the bracket in $K$ is $O(r^2)$ by Taylor expansion. As $r$ tends to infinity, $K=O(r^{-1/3})$. For rigor first restrict $a>\epsilon$, so all split integrals are finite. The combined term has the common restriction $e^{x+u}>\epsilon$. It converges absolutely as $\epsilon\downarrow0$ since $Z\in L^3$ and $K\in L^1$ (the only finite singularity has exponent $-2/3$). The nonnegative square term converges by monotone convergence, with a finite limit since the original deficit converges.

The primitive of $K(u)$ with respect to $u$ is

$$
P(r)=\tfrac32 r^{-2/3}\left[(1+r)^{1/3}+(1-r)_+^{1/3}-2\right].
$$

It vanishes at both ends, so $\int K=0$. Subtract $(2Z(x)^3+Z(x+u)^3)/3$ from $Z(x)^2Z(x+u)$ inside the combined integral without affecting the total. The difference is $-(z-w)^2(2z+w)/3$. Pairing opposite values of $u$ yields (1).

### Interior estimate

We use
$$
K(-u)\le -\frac49 r^{-4/3}\qquad (r=e^u>1).
$$
Indeed $h(s)=(1+s/2)/(1+s)^{2/3}$ satisfies
$$
h'(s)=\frac{s-1}{6(1+s)^{5/3}},\qquad
h''(s)=\frac{4-s}{9(1+s)^{8/3}}.
$$
On $(-1,1)$ the two factors in $h''$ are positive, decreasing and convex, so their product is convex. Thus $h''(s)+h''(-s)\ge 8/9$. Integrating twice gives $h(s)+h(-s)\ge 2+4s^2/9$. Take $s=1/r$.

Fix $x$ with $t=e^x\le N$ and write $T=N/t$. When $t>N$, $z=w=0$. In the region $1<r\le T$, monotonicity gives
$$
Y((r-1)t)\ge \max\{r^{-1}Y(t),Y(rt)\}.
$$
Consequently
$$
R_u v\ge H(r)\max\{r^{-1/3}z,w\},\qquad
H(r)=\frac{r+1}{2(r-1)}r^{-1/3}.
$$
The integrand in (1) is nonnegative here by the scalar estimate
$$
H(r)\ge r^{1/3}(A_u)_++(B_u)_+. \tag{2}
$$
Below we give the integer certificate.

### The contribution beyond the cutoff

For $r>T$ we have $w=0$. Until $r=T+1$, monotonicity of $k y_k$ gives
$$
Y((r-1)t)\ge y_N\ge \frac{\lceil t\rceil}N Y(t)\ge T^{-1}Y(t).
$$
Since $du=dr/r$, the part of the inner integral in (1) for $r>T$ is bounded below by
$$
z^3\left[\frac1T\int_T^{T+1} f(r)\,dr-\int_{\log T}^\infty A_u\,du\right],
\qquad f(r)=\frac{r+1}{2(r-1)r^{2/3}}.
$$
Here the second integral extends over the whole tail. The first term uses only the first unit of the tail. The function $f$ is convex as a product of positive decreasing convex factors, so the integral of $f$ is at least $f(T+1/2)$. Also
$$
\int_{\log T}^{\infty} A_u\,du
=\frac{-2P(T)+P(1/T)}3
\le T^{-2/3}\left(2-(1+T)^{1/3}\right)-\frac19 T^{-4/3},
$$
using the estimate for $K(-u)$ integrated over $u\ge\log T$. These estimates suffice for $T>1$, since $T=1$ is a null set in the outer integral.

Changing variables from $x$ to $T$, we now need only prove
$$
\int_1^\infty Z_T^3 J(T)\,\frac{dT}T\ge0,\qquad
Z_T=(N/T)^{2/3}Y(N/T),\qquad
J(T)=\frac{f(T+1/2)}T-\frac{2-(1+T)^{1/3}}{T^{2/3}}+\frac1{9T^{4/3}} .
$$
The estimate is integrated over $T$ because $J$ takes negative values. For $T\ge7$ it is positive. The other scalar estimates needed are
$$
J>0\text{ on }[1,2],\quad
\int_1^{3/2} J(s)\,\frac{ds}s>\frac{24}{100},\quad
\int_2^7(-J(T))_+\left(1+\frac{5}{4T}\right)^3dT<\frac{23}{100}. \tag{3}
$$

For $1\le s\le3/2$ and $2\le T\le7$,
$$
\frac{\lceil N/s\rceil}{\lceil N/T\rceil}\le T/s+1,\qquad
Z_T^3\le T\frac{(1+s/T)^3}{s} Z_s^3
\le T\left(1+\frac{5}{4T}\right)^3 Z_s^3 .
$$
The middle inequality follows from monotonicity of $k y_k$. For the last, $(1+s/T)^3/s$ is convex in $s$ by expansion. Check the endpoints, using $(1+3/(2T))/(1+5/(4T))\le14/13<(3/2)^{1/3}$. Thus with $M=\inf_{1\le s\le3/2} Z_s^3$, the positive contribution on $[1,3/2]$ is at least $24M/100$ and the total negative contribution in absolute value is at most $23M/100$. This proves the integrated estimate and hence the theorem.

### Reproducing the scalar estimates

The [script](../computations/mellin_check.py) uses rational arithmetic with cube roots rounded outward on a grid of mesh $10^{-7}$ by integer binary search. Its [output](../verification/mellin-results.txt) covers all cells.

For (2), $h$ is increasing on $[1,\infty)$ and $h(64)>2$, so $K(u)$ and $K(-u)$ are nonpositive past 64. On each interval $[a,b]$ of length $1/128$ between 1 and 64 use the lower bound $H(b)$ and upper bounds
$$
K(u)\le a^{-2/3}(2-h(a))_+,\qquad
K(-u)\le -\frac49 b^{-4/3}.
$$
Bound $r^{1/3}$ by $b^{1/3}$ in (2).

For (3), on each interval $[a,b]\subset[1,7]$ of length $1/1024$, use the lower bound
$$
J(T)\ge J_{a,b}:=\frac{f(b+1/2)}b-\frac{2-(1+a)^{1/3}}{a^{2/3}}+\frac1{9 b^{4/3}}.
$$
Each term is bounded in the indicated direction by monotonicity. Use $J_{a,b}/b$ for the positive integral and $(-J_{a,b})_+(1+5/(4a))^3$ for the cost, each multiplied by the cell width. The resulting strict rational comparisons prove (3).

## The sharp inequality for nonincreasing $kx_k$

**Theorem.** For any nonnegative finitely supported $x_k$ with $y_k=kx_k$ nonincreasing, we have $C\le 2AE_3$. The same conclusion holds for infinite sequences with finite $A$ and $E_3$ by truncation and monotone convergence. Only monotonicity of $y$ is assumed here.

The proof below is computer-assisted. It uses the continuum comparison, the square identity (1), and the upper bound for $K(-u)$ above. The key observation is that the region $1<r<2$ produces a square connecting the values at $r-1$ and $r$ in the remaining region $r>2$. We can then prove positivity separately on each arithmetic progression of ratios with step one.

### Exchanging the inputs

Write $A(r)=A_u,B(r)=B_u,R(r)=R_u$ in (1), where $u=\log r$. Set $e=11/20$. For $1<r<2$ we reserve $e z(z-w)^2\,dr\,dx$ from the integrand. By monotonicity,
$$z\le (r-1)^{-2/3}v,\qquad w\le (r/(r-1))^{2/3}v.$$
Thus the remainder is at least
$$
\frac{dr}r\,dx\ v(z-w)^2
\left[R(r)-\frac{A(r)_++er}{(r-1)^{2/3}}
-\left(\frac{r}{r-1}\right)^{2/3}B(r)_+\right].
$$
Substitute $(x,r)\mapsto (x+\log(r-1),r/(r-1))$. This involution exchanges $z,v$, preserves $w$, and replaces $dr/r$ by $dr/(r(r-1))$ in the new variables. The lower bound becomes
$d(r) z(v-w)^2\,dr\,dx$ for $r>2$, with $s=r/(r-1)$ and
$$
d(r)=\frac{\tfrac12(2r-1)r^{1/3}(r-1)^{1/3}
-(r-1)^{2/3}A(s)_+-r^{2/3}B(s)_+-er/(r-1)^{1/3}}{r(r-1)}.
$$

For $2\le r\le65$ the finite check below verifies $d(r)\ge0$ and, writing $a=A/r, b=B/r, c=R/r$, also
$$
c(r)\beta(r)\ge a(r)_++b(r)_+,\qquad \beta(r)=((r-1)/r)^{2/3}.
$$
For $r\ge65$, $d(r)\ge0$ follows directly. Indeed $A(s)_+,B(s)_+\le 2$ by $K(\log s)\le2$, $K(-\log s)\le0$. The numerator's first term is at least $(r/2)(r-1)^{2/3}$, and the three quantities subtracted sum to at most $6r^{2/3}$.

Fix $x$ with $z>0$, divide by $z^3$ and put $w_r=Z(x+\log r)/z$. For $z=0$ all remaining terms vanish by monotonicity. We have
$$
w_r\le(r/s)^{2/3}w_s \qquad(r\ge s\ge 1).
$$
For $r\ge2$ define
$$
F_r(V,W)=d(r)(V-W)^2+(1-W)^2[c(r)V-a(r)-b(r)W],\quad V=w_{r-1},\ W=w_r.
$$
It remains to show, for $1\le t\le 2$,
$$
e(1-w_t)^2+\sum_{j\ge1} F_{t+j}(w_{t+j-1},w_{t+j})\ge0. \tag{4}
$$
Indeed, integration in $t$ then covers the required range with measure $dr$. The negative parts are integrable by the $L^1$ bounds on $K$ used in (1).

### The tail

For $r\ge64$ we have
$$
K(\log r)\le 2r^{-2/3}-\tfrac12r^{-1/3},
$$
since $(1+r/2)/(1+r)^{2/3}\ge r^{1/3}/2$. Set $h(r)=r^{-1/3}(1-4r^{-1/3})/3$. Then $-A\ge h$, $-B\ge h/2$, and $R\beta\ge r^{-1/3}/2\ge 3h/2$. In particular $c\beta\ge a_++b_+$ holds also here.

We may clip every $w_r$ to $\min(w_r,1)$. This preserves the ratio bound and decreases all the squared differences in the first terms. In the second terms, if $W\le1$ the bracket can only decrease. For $W>1$ the old bracket is nonnegative by $V\ge\beta W$ and $c\beta\ge a_++b_+$, and the new term is zero.

Write $L=t+63\in[64,65]$. For $r=L+1,L+2,\ldots$,
$$
F_r(V,W)\ge\frac{h(r)}r g(W),\qquad g(W)=(1-W)_+^2(1+2W).
$$
The function $g$ is nonincreasing on $[0,\infty)$. For $s\in[r-1,r]$, $r/s\le65/64$ and $W\le(65/64)(s/L)^{2/3}w_L$. More explicitly,
$$
\frac{h(r)}r\ge\frac13(65/64)^{-4/3}s^{-4/3}(1-4s^{-1/3}).
$$
Multiply this by $g((65/64)(s/L)^{2/3}w_L)$, integrate over the unit interval and sum. Substitution $u=(L/s)^{1/3}$ and the bounds $L^{-1/3}(65/64)^{-4/3}\ge 6/25$, $4L^{-1/3}\le1$ give
$$
\sum_{j\ge64} F_{t+j}\ge
\frac6{25}\int_0^1 (1-u)g(H^2/u^2)\,du
=\frac6{25}\left(\frac12-\frac85 H+\frac32 H^2-\frac12 H^4+\frac1{10}H^6\right),
$$
where $H=\min(1,\sqrt{65 w_L/64})$. Denote this decreasing bound by $T(w_L)$.

### Finite certificate

Here is the verification of (4) up to the tail estimate. It uses a lower bound for the partial energy that depends only on the last value in the progression. Divide $[1,2]$ into 64 equal closed intervals with shared endpoints. Fix one such interval for $t$. At step $j$ write $[\ell,h]$ for the resulting interval for $r=t+j$. Use scale $S=10^8$. For $j=1,\ldots,63$ compute integers $a_*,b_*,c_*,d_*$ satisfying
$$
a_*\ge Sa(r),\quad b_*\ge Sb(r),\quad
0<c_*\le Sc(r),\quad 0<d_*\le Sd(r).
$$
The script uses outward rounding of cube roots on a grid of mesh $10^{-11}$, evaluating positive factors at the appropriate endpoints. In particular, for the upper bound on $K(\log r)$ we use
$$
\ell^{-2/3}\max\left(0,2-(1+\ell/2)/(1+\ell)^{2/3}\right)
$$
by monotonicity of $(1+r/2)/(1+r)^{2/3}$ for $r\ge1$. For $K(-\log r)$ we use $-4h^{-4/3}/9$. For $d$ we bound its numerator from below, checking positivity, and its denominator from above. The script also checks $c_*\beta(\ell)\ge(a_*)_++(b_*)_+$.

At step $j$ divide $[0,1]$ into bins of width $s_j/S$, shortening the last bin as needed. Use half-open bins, including 1 in the last bin. Begin with $s_0$ equal to $S\ell^{2/3}/2048$ rounded down at step zero, then choose
$s_j\ge s_{j-1}/\beta(\ell)$ by rounding up. The endpoint powers here also use outward rounding. Since $V\ge\beta(r)W$, the previous bin index $i$ for $V$ is at least the current index $k$ for $W$.

For each bin maintain an integer $p_k$ so that the energy in (4) through step $j$ is at least
$$
\frac{p_k}{S}(1-w_{t+j})^2\quad\text{if }w_{t+j}\text{ lies in bin }k.
$$
Initially all $p_k=eS$. To update from a previous bin $i$ to a current bin $k$ write their endpoints as $[v_0,v_1]$, $[w_0,w_1]$. For $W<1$ divide the new lower bound by $(1-W)^2/S$. This gives at least
$$
p_i q^2+d_*(q-1)^2+c_* v_0-a_*-\max(b_*w_0,b_*w_1),\qquad q=\frac{1-V}{1-W}.
$$
The verifier checks $p_i+d_*>0$, so the quadratic is minimized by clamping $d_* /(p_i+d_*)$ to
$$
\left[\frac{1-v_1}{1-w_0},\frac{1-v_0}{1-w_1}\right],
$$
where the right endpoint is infinite if $w_1=1$. For $W=1$ the desired lower bound is zero and follows from $(p_i+d_*)(1-V)^2\ge0$. Round the minimum quadratic and both nonintegral linear terms down separately, minimize over $i\ge k$, and cap the result above by $5S$. This gives a valid new $p_k$ by induction.

Finally check in every terminal bin
$$
\frac{p_k}{S}+\frac{T(w_1)}{(1-w_0)^2}>0.
$$
The verified minimum exceeds $0.0185$. This proves (4) since $T$ is decreasing and nonnegative. The square root in $T$ is rounded up before evaluation, which is safe by the integral formula.

The certificate consists of the [interval bounds](../computations/monotone/verify.py) and [integer dynamic program](../computations/monotone/verify.cpp). See the [verified margin](../verification/monotone.txt). Run these commands in their directory with assertions enabled. The Python portion uses exact rationals for the bounds, and the C++ portion uses signed integers with 128-bit intermediates for quadratic evaluation. Floating point is used only to display the result.

~~~sh
g++ -O3 -std=c++17 verify.cpp -o verify
python3 verify.py
~~~

### A quantitative remainder

In fact, the last verification proves that the expression in (4) is at least $(37/2000)(1-w_L)^2$ after clipping. Undoing the clipping and the normalization,
$$
D_{\rm disc}(y)\ \ge\ D_{\rm cont}(Y)\
\ge \frac{37}{2000}\int_{\mathbb R} Z(x)\int_{64}^{65}
\big[Z(x)-Z(x+\log r)\big]_+^2\,dr\,dx.
$$
For a nonzero finitely supported profile with last positive index $N$, the integrand is positive on $N/64<e^x\le N$. In particular the inequality is strict. The result also covers sequences supported on multiples of any fixed $q$ with $k x_{qk}$ nonincreasing, since replacing $x_k$ by its dilation multiplies both sides by $q^3$.
