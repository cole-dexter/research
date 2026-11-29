# A 30-digit exclusion test for ternary square shifts

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Journal-style PDF](a402459-ternary-finite-range.pdf) · [Standalone LaTeX source](a402459-ternary-finite-range.tex)

[Single-author arXiv version (PDF)](arxiv/a402459-ternary-finite-range.pdf) · [arXiv LaTeX source](arxiv/a402459-ternary-finite-range.tex)

Himesh Neupane asked whether a positive square written using only the ternary digits 0 and 1 can remain square when each digit increases by one. The OEIS entry reports a search through 16 digits. We exclude every digit length from 129 through 167 and every odd length from 169 through 255. Together with the earlier certified result through 128 digits, this excludes every length through 167 and every odd length through 255. The conjecture for all lengths remains open. [OEIS A402459](https://oeis.org/A402459) · [Earlier finite proofs](https://github.com/lefttosolve2/open-math-agents/pull/36859) · [Revised 128-digit proof](https://github.com/lefttosolve2/open-math-agents/pull/39226)

The 83 new length checks have a common sharp cutoff. Every parity-compatible factor pair in the search interval produces a putative square with a digit 2 in its lowest **30 ternary places**. One pair at length 144 avoids the digit 2 in the lowest 29 places. The cutoff refers to this factor interval and this digit test.

## From a digit shift to a divisor window

For a length $L$, let $R=(3^L-1)/2$, written as $L$ consecutive ones in ternary. Increasing each digit of a square $x^2$ adds $R$. If the resulting number is $y^2$, set $d=y-x$ and $e=y+x$. Then $de=R$, $d>0$ and $e=d+2x$. The leading digit of $x^2$ must be 1, so $2R+1=3^L\le 3x^2$. All its digits are at most 1, so $x^2\le R$. [Prior factor-pair reduction](https://github.com/lefttosolve2/open-math-agents/pull/31005)

These two bounds imply $4d<e<6d$. Indeed, for $t=e/d\ge1$ the quantity $x^2/R=(t-1)^2/(4t)$ increases with $t$. Its values at 4 and 6 are $9/16$ and $25/24$. Every solution therefore yields a divisor in the widened integer window
$$
R<6d^2,\qquad 4d^2\le R.
$$
For a divisor $d$ in this window the quotient $e=R/d$ determines the only possible root, $x=(e-d)/2$, whenever $d$ and $e$ have the same parity.

## The cutoff and its witness

We prove for each of the stated 83 lengths that every such divisor of matching parity gives a digit 2 in places 1 through 30 of $x^2$, counting from the units place. At $L=144$ the following pair lies in the window.
$$
\begin{aligned}
d&=7126978790030177896161950028415528,\\
e&=35606166442251090404361609836030980,\\
x&=14239593826110456254099829903807726.
\end{aligned}
$$
Lean checks $de=R$, $e=d+2x$, both window inequalities, and the two suffix tests. The first digit 2 from the right in $x^2$ is at place 30. [Formal statement and witness](../proofs/ternary-square-range/RangeCriterion.lean)

At the next even length, 168, the 30-place test already leaves a candidate. The formal certificate exhibits a factor pair whose first forbidden digit is at place 35. That pair fails the original square-shift condition at that digit. This explains why the common 30-place exclusion ends at length 167. [Length-168 witness](../proofs/ternary-square-range/RangeCriterion.lean)

## Certificate and verification

The certificate gives the factors of each $R$ and a recursive Lucas primality proof for each required prime above 100. For a proposed prime $p$ the certificate supplies a generator $a$ and the complete prime factorization of $p-1$. A verified binary exponentiation procedure checks $a^{p-1}\equiv1\pmod p$ and $a^{(p-1)/q}\not\equiv1\pmod p$ for every prime factor $q$ of $p-1$. Lean applies Lucas's criterion, checks all products, and verifies the primes up to 100 by direct computation. The Cunningham Project's November 2026 tables supplied repunit factor hints. FactorDB and FLINT assisted with factoring the auxiliary integers $p-1$. All needed numerical inputs are included. [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/) · [FactorDB](https://factordb.com/) · [FLINT](https://flintlib.org/) · [Lucas verifier](../proofs/ternary-square-range/PrimeCertificates.lean)

The divisor tree branches on each prime occurrence. At a node let $v$ be the product already selected and $u$ the product of unassigned primes. All descendants lie between $v$ and $vu$, so the checker can discard a branch when this interval misses the search window. A leaf tests parity and inspects up to 30 ternary digits. The Lean coverage proof shows that the tree reaches every divisor in the window. The computation establishes absence at the stated lengths by *exhaustion*, without any assumption about the distribution of divisors among residue classes. [Divisor coverage proof](../proofs/ternary-square-range/WindowSearch.lean) · [Earlier all-depth residue counts](https://github.com/cole-dexter/research/pull/7)

A second enumeration, using prime exponents to visit each divisor once, counts 5,114,732 divisors over the 83 rows, 14,275 inside the windows, and 7,281 of matching parity. One of those 7,281 requires thirty places. These counts describe the independent enumeration. The Lean theorem directly certifies the universal rejection and the sharpness witness. [Verification instructions and census](../notes/OEIS-A402459-ternary-finite-range.md)
