# Minimal recurrence orders for bounded-displacement derangements

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

Let $a_k(n)$ count the permutations $\pi$ of $\{1,\ldots,n\}$ satisfying $1\leq |\pi(i)-i|\leq k$ for every $i$, and set $a_k(0)=1$. In 2015 Václav Kotesovec conjectured that the recurrence order of column $k$ is $d_k=(\binom{2k}{k}+2^k)/2$. His width-six entry gives a recurrence of order 494. The entries for widths seven through nine identify their orders as conjectural. [OEIS A259776](https://oeis.org/A259776) · [Width six](https://oeis.org/A259779) · [Width seven](https://oeis.org/A259780) · [Width eight](https://oeis.org/A259781) · [Width nine](https://oeis.org/A259782)

**Theorem.** The least order of a homogeneous constant-coefficient recurrence over $\mathbb Q$ is **1,780** for $a_7$, **6,563** for $a_8$, and **24,566** for $a_9$. The same orders hold when the recurrence may start at an arbitrary finite index.

## Upper bound

The sequence is the permanent of the open symmetric Toeplitz matrix with ones on offsets $\pm1,\ldots,\pm k$ and zeros elsewhere. Alekseyev and Khomovsky prove the upper bound $d_k$ for every such symmetric band, including this specialization. [Alekseyev and Khomovsky, Theorem 5.2](https://arxiv.org/abs/2609.23224)

For completeness, reveal equally many rows and columns together. Record which of the last $k$ row and column positions have not yet been matched. These two subsets have equal cardinality. Each new row can match an available old column or remain unmatched, and the new column has the analogous choice of old row. A vertex at distance $k$ must be matched before it leaves the available window. Each perfect matching uniquely determines these choices. The count of walks from the empty state back to itself after $n$ steps is therefore $a_k(n)$.

The transfer commutes with transposition of the two subsets. There are $\sum_j\binom{k}{j}^2=\binom{2k}{k}$ ordered states and $2^k$ states fixed by transposition. The initial vector is invariant. Its orbit lies in an invariant subspace of dimension at most $d_k$, so Cayley–Hamilton supplies a recurrence from the start.

## An invertible transfer

A second transfer reveals one row at a time. Before row $i$, encode occupied columns in $[i-k,i+k-1]$ as a bit mask, with the oldest column at the low end. Start with the low $k$ bits set, treating nonpositive columns as unavailable. Append a free position on the right, select a free position other than the central one, require the low bit to be set, then discard the low bit. The mask retains exactly $k$ occupied positions. Returning to the initial mask after $n$ moves uses columns $1$ through $n$ exactly once and uses no larger column. This identifies the walk count with $a_k(n)$.

Sort source masks by their low bit and destination masks by their high bit. A source with low bit zero must select that position and reaches a distinct destination with high bit zero. This correspondence is bijective by shifting the destination back. From a source with low bit one, selecting the appended position gives a bijection to destinations with high bit one. All other moves lead to destinations with high bit zero. The matrix is block triangular with permutation matrices on its diagonal, so it has determinant $\pm1$.

The characteristic recurrence of this matrix has a nonzero constant coefficient. It holds for any linear combination of shifts of $a_k$. Consequently the residual of an eventual recurrence that vanishes for all large indices also vanishes at each earlier index, by backward substitution.

## Lower bound

Work over $\mathbb F_{65521}$ with $s_i=a_k(i+1)$ reduced modulo the prime. Write $d=d_k$ and $S(x)=\sum_{i=0}^{2d-1}s_i x^i$. The attached residue polynomials satisfy

$$Q S\equiv P\pmod{x^{2d}},\qquad \deg Q=d,\quad \deg P<d,\quad Q(0)=1,\quad \gcd(P,Q)=1.$$

Suppose the $d$ by $d$ Hankel matrix $H_{ij}=s_{i+j}$, indexed from zero, had a nonzero null vector $r$. Put $R(x)=\sum_{j=0}^{d-1}r_j x^{d-1-j}$. The coefficients of $RS$ at degrees $d-1$ through $2d-2$ vanish. Thus $RS\equiv T\pmod{x^{2d-1}}$ for a polynomial of degree at most $d-2$. Multiplying by $Q$ gives $RP\equiv QT\pmod{x^{2d-1}}$. Both sides have degree at most $2d-2$, so they are identical. Coprimality would then force $Q$ to divide $R$, contrary to $0\leq\deg R<d$.

The determinant of the integer Hankel matrix is therefore nonzero modulo 65,521 and in particular nonzero over the rationals. A recurrence of order smaller than $d$ valid from the start would make its columns dependent. The invertible transfer extends this conclusion to eventual recurrences.

**Corollary.** At the certified widths, the minimal order is also $d_k$ for the generic symmetric banded Toeplitz permanent over its rational-function field, both with a free diagonal and with the diagonal fixed to zero. The Hankel determinant is a polynomial in the diagonal parameters and is nonzero at our integer specialization. The same state-space upper bound applies to both families.

## Finite certificates

The two term generators encode distinct transfer systems. Each reproduced every term used in the certificates. The independent C++ verifier checked the truncated product by convolution and coprimality by the Euclidean algorithm. Berlekamp–Massey was used to propose coefficients. The lower-bound argument uses the checked identities. The files give finite-field certificates for the recurrence orders over $\mathbb Q$.

| Width | Terms from $a_k(0)$ | Degree of $P$ | Degree of $Q$ | Leading coefficient of $Q$ | Last nonzero Euclidean remainder |
|---:|---:|---:|---:|---:|---:|
| 7 | 3,561 | 1,779 | 1,780 | 1 | 65,128 |
| 8 | 13,127 | 6,562 | 6,563 | 65,520 | 48,484 |
| 9 | 49,133 | 24,565 | 24,566 | 65,520 | 19,044 |

At width seven, direct elimination gives $\det H\equiv 38{,}307\pmod{65{,}521}$. The generated residues agree with every entry in the published b-files, through index 1,000 for widths seven and eight and through index 300 for width nine. Verification instructions and the boundaries of the Lean proof accompany the certificates. [Verification note](../notes/bounded-displacement-recurrence-orders.md) · [Width-seven b-file](https://oeis.org/A259780/b259780.txt) · [Width-eight b-file](https://oeis.org/A259781/b259781.txt) · [Width-nine b-file](https://oeis.org/A259782/b259782.txt)
