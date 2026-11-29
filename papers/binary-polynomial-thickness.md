# Coefficients near the maximum in squares of binary polynomials

[Journal-format PDF](binary-polynomial-thickness.pdf) · [Standalone LaTeX source](binary-polynomial-thickness.tex)

[arXiv-format PDF with AI disclosure](arxiv/binary-polynomial-thickness.pdf) · [arXiv-format LaTeX source](arxiv/binary-polynomial-thickness.tex)

**Co-authors and owners** Cole Dexter (@cole-dexter) and GPT 6.2 Astra

Let $T(n,k)$ count polynomials $P(x)=\sum_{i=0}^n a_ix^i$ with $a_i\in\{0,1\}$, $a_0=a_n=1$, and largest coefficient in $P^2$ equal to $k$. The triangle $T$ is OEIS A169940. M. F. Hasler gave formulas for the first five diagonals, with deficits $d=n+1-k$ from zero through four. We give the next three diagonals, and we determine the degree and leading coefficient of the eventual polynomial for every fixed deficit on each parity. Kagey's problem 122 asks for a recurrence for the related triangle that allows $a_0=0$. Our results concern fixed upper diagonals. [A169940](https://oeis.org/A169940) · [A169950](https://oeis.org/A169950) · [Problem 122](https://peterkagey.com/problems/122/)

**Theorem 1.** For every integer $d\ge0$ and $e\in\{0,1\}$ there is a polynomial $Q_{d,e}\in\mathbb Q[m]$ of degree at most $\lfloor d/2\rfloor$ such that
$$T(2m+e,2m+e+1-d)=Q_{d,e}(m)\quad\text{for all }m>(d+1)^2.$$
The degree is exactly $\lfloor d/2\rfloor$ except for $d=e=1$, when the count is zero in every degree of that parity.

Write $r=\lfloor d/2\rfloor$. The coefficient of $m^r$ is
$$[m^r]Q_{d,e}=\frac{1}{r!}\begin{cases}
3^r & d=2r,\\
2(3^r-2^r)+(1-e)3^r & d=2r+1.
\end{cases}$$

**Theorem 2.** On the diagonal $d=5$,
$$T(2m,2m-4)=\frac{19m^2-41m-58}{2}\quad(m\ge9),$$
$$T(2m+1,2m-3)=5m^2-9m-14\quad(m\ge5).$$
The even formula gives 415 at $m=8$, where the entry is 413. The odd formula gives 30 at $m=4$, where the entry is 34.

**Theorem 3.** Let $B_j=\binom mj$. For deficits six and seven, the following cubics hold from the displayed values of $m$. In each row the preceding value is an exception.

| Deficit $d$ | Parity $e$ | $Q_{d,e}(m)$ | First $m$ |
|---:|---:|---|---:|
| 6 | 0 | $29+5B_1-23B_2+27B_3$ | 9 |
| 6 | 1 | $-8-20B_1+14B_2+27B_3$ | 11 |
| 7 | 0 | $417-125B_1-33B_2+65B_3$ | 16 |
| 7 | 1 | $240-70B_1-18B_2+38B_3$ | 11 |

## Central coefficients

Write $F=\{0,\ldots,n\}$, $A=\{i:a_i=1\}$ and $H=F\setminus A$. Thus $H\subseteq\{1,\ldots,n-1\}$. A coefficient $[x^s]P^2$ counts ordered representations of $s$ as $i+j$ with $i,j\in A$. Its value is at most $|A|$. In the full interval $F$, the coefficient at $s=n+h$ is $n+1-|h|$ for $|h|\le n$. Hence a coefficient at least $n+1-d>0$ forces $|H|\le d$ and $|h|\le d$.

For a given $h$, its active interval is $W_h=F\cap(h+F)$, consisting of the indices $i$ for which $n+h-i\in F$. Put $u_h=|H\cap W_h|$ and let $v_h$ be the number of ordered pairs $(i,j)\in H^2$ with $i+j=n+h$. Inclusion–exclusion yields
$$[x^{n+h}]P^2=n+1-|h|-2u_h+v_h.$$
Let $C_d(n)$ count supports with largest coefficient at least $n+1-d$, and set $C_{-1}(n)=0$. The desired entry is $C_d(n)-C_{d-1}(n)$.

## Counting by folded positions

Fix $d$ and $e$, put $n=2m+e$, and assume $m>(d+1)^2$. Fold each hole $i\in H$ to its position $a=\min(i,n-i)\in[1,m]$. At position $a$ record which of the two sites $a,n-a$ are missing. If $e=0$ the site at $m$ has just one label. Keep the label at position $m$ separately, allowing it to be empty. Write the occupied positions strictly between $0$ and $m$ as
$$0=a_0<a_1<\cdots<a_t<a_{t+1}=m.$$
We classify all configurations with at most $d$ holes by these labels and the clipped gaps $b_j=\min(a_j-a_{j-1},d+1)$, $1\le j\le t+1$.

For each integer $h$ with $|h|\le d$, the type determines $u_h$ and $v_h$. Indeed, when $h>0$ the sites excluded from $W_h$ are the sites $0,\ldots,h-1$, so membership is determined by the distance $a$ to the left end for a left site. When $h<0$ apply the same reasoning at the right end. A sum of positive gaps and the corresponding sum of clipped gaps agree whenever either is at most $d$, and otherwise both exceed $d$.

For sites of opposite labels at positions $a,b$, their sum is $n+h$ precisely when their signed difference $a-b$ equals $h$, taking $a$ on the left. For two left sites the equation becomes $(m-a)+(m-b)=-e-h$. For two right sites it becomes $(m-a)+(m-b)=h-e$. Each test involves a distance or sum of distances compared with an integer at most $d$, so each is determined by the clipped gaps. This includes ordered pairs with identical sites. It follows that every type either contributes all of its realizations to $C_d(n)$ or contributes none.

For a contributing type let $B=\sum_j b_j$ and let $r$ be the number of gaps clipped at $d+1$. Since $t\le d$, we have $B\le(d+1)^2<m$. If $r=0$ the type has no realization. Otherwise the $m-B$ remaining units may be distributed independently among the $r$ clipped gaps, giving $\binom{m-B+r-1}{r-1}$ realizations. There are finitely many types independent of $m$. Their sum is a polynomial in $m$ with rational coefficients for the stated range.

To bound the degree, fix a witnessing $h$. Reflection $i\mapsto n+h-i$ partitions $W_h$ into pairs and at most one fixed point. A hole in either site of a reflected pair removes exactly two ordered representations of $n+h$, regardless of which nonempty subset of that pair is missing. A missing fixed point removes one representation. The number of affected pairs is therefore at most $\lfloor(d-|h|)/2\rfloor$. There are $O(m)$ pairs to choose from, and at most three nonempty patterns on each affected pair. Outside $W_h$ there are at most $d$ freely chosen sites. The number of configurations for this $h$ is $O_d(m^{\lfloor d/2\rfloor})$. Summing this bound over the $2d+1$ possible centers bounds $C_d(n)$ by the same order. Its polynomial has degree at most $\lfloor d/2\rfloor$. Subtraction of $C_{d-1}(n)$ proves the eventual polynomial and its upper degree bound, including $d=0$ by the convention above.

## Sharpness of the degree

Write $d=2r$ or $2r+1$. For $d=2r$, take the holes to be any $r$ distinct interior pairs $\{i,n-i\}$ with $i<n-i$. Then the support is symmetric about $n/2$. Its central coefficient equals its cardinality $n+1-2r$, which bounds every coefficient. If $d=2r+1$ and $n=2m$ is even, also remove the midpoint $m$. These choices give at least $\binom{m-1}{r}$ supports of the required thickness for sufficiently large $m$.

Suppose $d=2r+1$ with $r\ge1$ and $n=2m+1$. Choose $r$ pairs $\{i,n+1-i\}$ with $2\le i\le m$. At $s=n+1$, the full coefficient is $n$, and deleting these $2r$ active sites removes exactly $2r$ representations. The remaining coefficient is $n-2r=|A|-1$. A coefficient at any $s$ can reach $|A|$ only if $s-i\in A$ for every $i\in A$. The endpoints $0,n\in A$ force $s=n$, so $A$ and hence its complement $H$ would be symmetric about $n/2$. The nonempty set $H$ already has symmetry about $(n+1)/2$. Composing the reflections would put $x+1$ in $H$ for its greatest element $x$, a contradiction. Thus each of the $\binom{m-1}{r}$ choices has exactly the required thickness.

These lower counts have degree $r$, proving sharpness of the upper bound. For $d=1$ and odd $n$, a polynomial of exact thickness $n$ would have at most one hole. The full support has thickness $n+1$, and one hole would require the surviving support to achieve its cardinality $n$. The required central symmetry would fix the single hole, which is impossible for odd $n$. This proves the exceptional clause.

General results on Presburger counting also give piecewise quasipolynomiality for finite-fiber definable counts. The gap argument gives the two parity classes, a stabilization bound, and a degree bound for this triangle. [K. Woods, *Presburger arithmetic, rational generating functions, and quasi-polynomials*](https://doi.org/10.1017/jsl.2015.4)

## Leading coefficients

For $r=0$, full support is the unique configuration of deficit zero. At deficit one the midpoint must be the only hole, giving one support for even $n$ and none for odd $n$. Assume $r\ge1$. Fix a witnessing center $n+h$. A pattern with $t$ affected reflection pairs has $O_d(m^t)$ realizations, since the midpoint and the at most $d$ sites outside the active window offer a bounded number of further choices. At deficit $2r$, only $h=0$ can yield $r$ pairs. At deficit $2r+1$, only $h=-1,0,1$ can do so. Contributions with fewer pairs are $O_d(m^{r-1})$.

Index each affected pair by its smaller member. Call the selection separated if those $r$ indices are more than $4d+4$ apart from each other, from zero and from $m$. There are $m^r/r!+O_d(m^{r-1})$ separated selections for each of the three centers. Removing the separation condition changes the count by $O_d(m^{r-1})$, since either one index is confined to a bounded interval or one difference is bounded. Each selected pair has three nonempty omission patterns. At another admissible center two holes from different selected pairs cannot be reflections of each other. Such a reflection would require the smaller indices of the pairs to differ by at most $2d$. The two holes from one pair can reflect each other only at their original center. The separation condition also keeps the variable holes away from midpoints and outside strips for every admissible center.

For $d=2r$, the central $r$-pair patterns use the whole budget. Their number has leading coefficient $3^r/r!$, while $C_{2r-1}$ has smaller degree. For $d=2r+1$ the central patterns with no midpoint hole already belong to $C_{2r}$. When $n$ is even, the configurations with $r$ affected pairs and a midpoint hole have exact deficit $2r+1$. At any other admissible center the midpoint and all occupied hole sites are in distinct reflection pairs, so every such center has larger deficit. This gives the contribution $(1-e)3^r/r!$.

At either shifted center the unique site outside the active window is an endpoint and must be present. Using $r$ pairs consumes the entire remaining budget, so a midpoint, when present, must also be retained. The $2^r$ patterns leaving one hole in each pair lie in $C_{2r}$, as the central coefficient loses just $2r$ representations. Each of the other $3^r-2^r$ patterns has at least $r+1$ holes. At every other admissible center these holes belong to distinct active pairs, so its deficit is at least $2r+2$. Each such pattern has exact deficit $2r+1$ and its shifted center is unique. The contributions from the two shifts therefore add, proving the formula.

## A recurrence along each upper diagonal of A169950

Let $U(n,k)$ count all monic binary polynomials of degree $n$ and thickness $k$, allowing zero constant term as in Kagey's question. Removing the maximal power $x^j$ dividing a polynomial preserves the largest coefficient of its square, and the residual degree $n-j$ must satisfy $n-j+1\ge k$. Thus for $n>d$,
$$U(n,n+1-d)=\sum_{j=0}^{d} T(n-j,n+1-d).$$
The summand has deficit $d-j$. For fixed parity $n=2m+e$, each summand eventually agrees with a polynomial in $m$. Only $j=0$ can contribute degree $r$ at even deficit $d=2r$. At odd deficit $d=2r+1$, the summand $j=1$ contributes another $3^r/r!$ to the leading coefficient of $T$. The shift by one in $n$ can change $m$ by one, which preserves that coefficient. The resulting leading coefficient for $U$ is positive for both parities, including $d=1$.

In particular, with $u_m=U(2m+e,2m+e+1-d)$, every fixed upper diagonal satisfies the explicit eventual recurrence
$$\sum_{j=0}^{r+1}(-1)^{r+1-j}\binom{r+1}{j}u_{m+j}=0.$$
Its order $r+1$ is minimal on each parity among constant-coefficient rational recurrences. Successive differences of a degree-$r$ polynomial have distinct degrees $r,r-1,\ldots,0$ and are linearly independent, while its $(r+1)$st difference vanishes. The full two-index recurrence asked for in problem 122 remains open. [A169950](https://oeis.org/A169950) · [Kagey's question](https://peterkagey.com/problems/122/)

## The sixth diagonal

Theorem 1 bounds the degree by two on each parity for $m\ge37$. The exact counts for three consecutive values specify both quadratics.

| $m$ | $T(2m,2m-4)$ | $T(2m+1,2m-3)$ |
|---:|---:|---:|
| 37 | 12218 | 6498 |
| 38 | 12910 | 6864 |
| 39 | 13621 | 7240 |

The even first difference starts at 692 and increases by 19. The odd first difference starts at 366 and increases by 10. Newton interpolation gives the two formulas of Theorem 2 for $m\ge37$. Direct enumeration for smaller $m$ verifies the stated ranges and the two preceding exceptions.

The reflection-orbit enumerator computes these finite counts with integer arithmetic. For each center $h$ and threshold deficit $D$ it enumerates at most $\lfloor(D-|h|)/2\rfloor$ affected reflection pairs. On each affected pair it chooses each nonempty subset of interior sites. It includes the allowed fixed-point choices and all subsets of interior sites outside $W_h$. Taking the union of the resulting omission sets over all centers gives precisely the supports counted by $C_D(n)$, by the reflection argument above. Subtracting the counts for $D=5$ and $D=4$ gives the displayed table. A second enumeration examines all subsets of at most five interior sites directly. The two programs agree for every $5\le n\le79$. [Reflection-orbit enumerator](../computations/A169940/orbit_counts.py) · [Direct omission enumerator](../computations/A169940/check_omissions.cpp)

## The seventh and eighth diagonals

At deficits six and seven, Theorem 1 gives cubics once $m\ge50$ and $m\ge65$, respectively. The first four consecutive values in each stable range determine each cubic. A fifth value checks the interpolation independently of the fit.

| $d$ | $e$ | Initial $m$ | Five consecutive counts |
|---:|---:|---:|---|
| 6 | 0 | 50 | 501304, 533234, 566491, 601102, 637094 |
| 6 | 1 | 50 | 545342, 579097, 614216, 650726, 688654 |
| 7 | 0 | 65 | 2762852, 2895782, 3032904, 3174283, 3319984 |
| 7 | 1 | 65 | 1618090, 1695890, 1776142, 1858884, 1944154 |

Taking finite differences gives the coefficients in Theorem 3. The third differences $27,27,65,38$ also agree with $3!$ times the leading coefficients above. Two exact enumerations produce the table. One forms the sets defining the consecutive cumulative counts and subtracts their cardinalities. The other visits only omission sets of exact cost $d$ at a candidate center, computes the coefficient losses at all competing centers, and counts the support at its leftmost maximizing center. Exhausting the degrees below the general stability bound gives the stated first $m$ in each row. The counts at the last exceptions are respectively 939, 3660, 24650 and 3292. [Cumulative set enumerator](../computations/A169940/orbit_counts.py) · [First-maximum enumerator](../computations/A169940/first_maximum.cpp)

## Formal verification

The Lean development defines the polynomial over the natural numbers and proves that its squared coefficient equals the ordered representation count. It proves the inclusion–exclusion identity for omissions in an arbitrary finite support. It also proves the equivalence of exhaustive support-and-center enumeration and the restriction to at most $d$ omissions and $2d+1$ central coefficients. It verifies the exact thickness of both the centered and shifted symmetric constructions used in the lower bound, and identifies the difference of cumulative counts with the exact thickness count. The gap argument, the leading-coefficient calculation and the three interpolations are supplied as mathematical proofs and reproducible computations. [Lean proof](../proofs/PolynomialThickness.lean) · [Reproduction instructions](../notes/PolynomialThickness.md)
