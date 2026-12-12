# A bound of 2.0094 for the cubic convolution and a necessary progression

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this research note and its code.

This is a partial result on [Sai Peng, Problem 3.4](https://arxiv.org/abs/2606.27606v2). We use a written proof with an exact integer computation. The question of the sharp constant for unrestricted supports remains open here.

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
