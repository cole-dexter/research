# An exact divisor sieve for the ternary square-shift problem

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Journal-style PDF](a402459-ternary-divisor-sieve.pdf) · [Standalone LaTeX source](a402459-ternary-divisor-sieve.tex)

[Single-author arXiv version (PDF)](arxiv/a402459-ternary-divisor-sieve.pdf) · [arXiv LaTeX source](arxiv/a402459-ternary-divisor-sieve.tex)

OEIS A402459 asks whether a positive square whose ternary digits all belong to $\{0,1\}$ can remain square after every digit increases by one. For a square $x^2$ with $L$ digits, the shifted number is $x^2+R_L$, where $R_L=(3^L-1)/2$. If that number equals $y^2$, the factors $d=y-x$ and $e=y+x$ satisfy $de=R_L$. A prior Lean reduction constrains their relative sizes, and a merged proof excludes solutions through 128 digits. Its verification code checks the lowest 24 digits of candidate squares for a forbidden digit before examining the full expansion. [OEIS A402459](https://oeis.org/A402459) · [Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/31005) · [Finite proof on main](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a402459.R1.H1.lean)

We give a necessary condition on $d$ for every length. For each $1\le k\le L$, its class modulo $3^k$ must lie in an explicitly defined set $S_k$. Among the $2\cdot3^{k-1}$ unit classes, the fraction surviving is at most $9(2/3)^k$. At $k=32$ exactly 25,511,523,450 of 1,235,346,792,567,894 classes survive, approximately one in 48,423.

## The residue sets

Let $G_k$ consist of the multiples of three modulo $3^k$ whose squares have no digit 2 in their lowest $k$ ternary places, including leading zeros within those places. Define $S_k$ to consist of all residues $d$ for which some $x\in G_k$ satisfies
$$
d(d+2x)\equiv R_k\pmod {3^k}.
$$
These definitions depend only on $k$. For $L\ge k$, we have $R_L\equiv R_k\pmod {3^k}$. An actual pair of squares gives $d(d+2x)=R_L$, and reducing modulo three forces $3\mid x$ and $3\nmid d$. The digit hypothesis then puts $x\bmod 3^k$ in $G_k$ and $d\bmod 3^k$ in $S_k$.

For $j\ge1$ at even depth, and $j\ge0$ at odd depth, the exact counts are
$$
|S_{2j}|=6(4^j-3^j),\qquad
|S_{2j+1}|=12\cdot4^j-10\cdot3^j.
$$
The comparison with the unit-group size yields the stated proportion bound. It counts residue classes. The actual divisors of $R_L$ may concentrate in the surviving classes, and the existence of a solution beyond the verified finite range remains open.

## Two factor residues per root

Fix a residue $x$ divisible by three and write $f_x(d)=d(d+2x)$. On each of the two unit classes $d\equiv c\pmod3$, with $c=1,2$, this map takes values congruent to one modulo three. For $d_1,d_2$ in the same class,
$$
f_x(d_1)-f_x(d_2)=(d_1-d_2)(d_1+d_2+2x).
$$
The second factor is congruent to $2c$ modulo three, hence invertible modulo $3^k$. Thus the map is injective on each class. Its domain and its target class both have $3^{k-1}$ elements, so the equation $f_x(d)=R_k\bmod 3^k$ has exactly one solution on each class. Conversely, fixing $d$ determines $x$ uniquely because $2d$ is invertible. The pairs belonging to different elements of $G_k$ therefore give disjoint sets of factor residues, and $|S_k|=2|G_k|$.

## Counting the square suffixes

Write $U_k$ for the number of unit roots modulo $3^k$ whose squares pass the digit test. At depth one both unit roots pass. Given a root $x$ at depth $k\ge1$, its three lifts are $x+t3^k$ for $t=0,1,2$. Squaring preserves each of the lowest $k$ digits. The next digit changes relative to that of $x^2$ by $2xt$ modulo three. Thus exactly two lifts pass when $x$ is a unit, and $U_k=2^k$ for $k\ge1$.

Write $D_k=|G_k|$. For a root of the form $3z$, its square $9z^2$ has two trailing ternary zeros. The depth-$(k+2)$ test therefore reduces to the depth-$k$ test on $z^2$. Each possible $z\bmod3^k$ has three lifts modulo $3^{k+1}$, giving
$$
D_{k+2}=3(D_k+U_k).
$$
The initial values are $D_0=D_1=1$ and $U_0=0$. Substitution in this recurrence gives $D_{2j}=3(4^j-3^j)$ for $j\ge1$ and $D_{2j+1}=6\cdot4^j-5\cdot3^j$ for $j\ge0$. Doubling gives the count above.

## Lean statements

The theorem `TernarySuffix.shifted_square_obstruction` uses Mathlib's ternary digit expansion of $x^2$, increases each digit, and assumes the resulting natural number equals $y^2$. Its conclusion is membership of $y-x\bmod 3^k$ in the finite sieve. The theorems `sieve_even`, `sieve_odd`, `sieve_bound` and `sieve_at_32` prove the two counts, their bound, and the example. [Lean source](../proofs/OEIS-A402459-ternary-sieve.lean)
