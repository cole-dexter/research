# Two-digit solutions and extremal values for OEIS A402459

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Journal-style PDF](a402459-two-digit.pdf) · [Standalone LaTeX source](a402459-two-digit.tex)

[Single-author arXiv version (PDF)](arxiv/a402459-two-digit.pdf) · [arXiv LaTeX source](arxiv/a402459-two-digit.tex)

For a base $b\ge 4$, let $a(b)$ be the least positive square whose base-$b$ digits can all be increased by one, without carrying, to give another square. Himesh Neupane gave the upper bound $a(b)\le b^2/4$ for even bases and recorded $b=56$ as the first strict example. We characterize every base admitting a two-digit solution. These are all even bases $b\ge4$ and exactly the odd bases $b\equiv3\pmod4$ with $b\ge23$. We also determine both limiting extremes of $a(b)/b^2$ on even bases. [OEIS A402459](https://oeis.org/A402459)

$$
\liminf_{\substack{b\to\infty\\ b\ {\rm even}}}\frac{a(b)}{b^2}=0,
\qquad
\limsup_{\substack{b\to\infty\\ b\ {\rm even}}}\frac{a(b)}{b^2}=\frac14.
$$

The upper envelope is attained whenever $b+1$ is prime. The exact linear lower bound $a(b)=b$ is attained precisely at bases $b=x^2$ for which $2x^2+1=y^2$. In particular, the normalized minimum tends to zero on an explicit subsequence.

## Which odd bases admit a two-digit solution?

Suppose $b$ is odd and a two-digit square $x^2$ shifts to $y^2$. Then $y^2-x^2=b+1$ is even, so $x$ and $y$ have the same parity. Squares of the same parity agree modulo four. Therefore $b\equiv3\pmod4$, and $y\ge x+2$ gives $4x+3\le b\le x^2$. These inequalities force $x\ge5$ and $b\ge23$.

Conversely, write $b=4t+3$ with $t\ge5$. The square $t^2$ has exactly two digits and $(t+2)^2-t^2=b+1$. Its leading digit is less than $t$. If its units digit were $b-1$, then $b$ would divide $t^2+1$, hence also
$$
16(t^2+1)-(4t+3)(4t-3)=25.
$$
No integer $b\ge23$ congruent to $3$ modulo four divides $25$. Thus both digits can be increased, yielding the promised square. At the first base $b=23$, the construction sends $25$ to $49$, the example in the OEIS entry.

## The lower envelope

A positive one-digit square would have to increase by one to another square. Positive consecutive squares differ by at least three, so every admissible square is at least $b$. In base $b$, the number $b$ has digits $10$, which shift to $21$, with value $2b+1$. Hence $a(b)=b$ if and only if $b=x^2$ and $2b+1=y^2$.

The Pell equation $y^2-2x^2=1$ has the solution $(x,y)=(2,3)$. The recurrence
$$
(x,y)\longmapsto(3x+2y,\;4x+3y)
$$
preserves the equation and the evenness of $x$, and strictly increases $x$. It produces even bases $4,144,4900,\ldots$ satisfying $a(b)/b^2=1/b$. This proves the liminf assertion.

## The upper envelope

Write $b=2t$ with $t\ge2$. For $t=2q+r$, where $r\in\{0,1\}$, the two digits of $t^2$ are $q,tr$. Both are smaller than $b-1$. Their shift has value $t^2+b+1=(t+1)^2$. This proves the stated upper bound and ensures that a least solution exists for every even base under consideration.

Now suppose $p=b+1=2t+1$ is prime. Any admissible square $x^2<t^2$ would have two digits, since $b\le x^2<t^2<b^2$. For its shifted square $y^2$ we would have
$$
(y-x)(y+x) = y^2-x^2 = b+1 = p.
$$
As $y>x\ge1$, the only possible factorization is $y-x=1$, $y+x=p$. This forces $x=t$. Thus $a(2t)=t^2$ whenever $2t+1$ is prime. There are arbitrarily large primes of this form, and the normalized value is $1/4$ on each corresponding base.

## A finite divisor formula at even bases

For $b=2t\ge4$, every minimum is a two-digit square $x^2$ with $b\le x^2\le t^2$. Enumerate the positive factor pairs $uv=b+1$ with $u<v$. The factors are odd. Put $x=(v-u)/2$ and retain the pair exactly when
$$
b\le x^2\le t^2\quad\text{and}\quad x^2\bmod b\ne b-1.
$$
Then $a(b)$ is the smallest retained $x^2$. Equivalently, take the largest retained divisor $u$, since $(b+1)/u-u$ strictly decreases with $u$.

Indeed, shifted two-digit squares satisfy $y^2-x^2=b+1$, giving $u=y-x$ and $v=y+x$. Conversely a retained factor pair gives $y=(u+v)/2$ with $y^2=x^2+b+1$. The leading digit of $x^2$ is smaller than $t$ because $x^2\le t^2<bt$, so it can be increased. The residue test says exactly that its units digit can be increased too. The upper-bound construction gives an eligible factor pair. At $b=56$ the pair $(3,19)$ gives $x=8$ and $a(56)=64$.

## Formal scope

The Lean file encodes a canonical nonempty base expansion with positive leading digit. Its inductive rule appends one allowable units digit at a time to the input and its incremented counterpart. The theorem `two_digit_bases` classifies the bases. The theorem `minimum_iff_least_candidate` proves the finite divisor formula. The theorem `minimum_base_iff` gives the exact equality criterion. Theorems `normalized_upper_bound`, `arbitrarily_large_upper` and `normalized_arbitrarily_small` give the pointwise bound and the two limiting statements as exact integer inequalities. The separate conjecture concerning the absence of a base-three solution remains open. Its existing Lean reduction and finite check cover up to 128 ternary digits. [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/31005) · [Finite theorem](https://github.com/lefttosolve2/open-math-agents/pull/36859)
