# Kotesovec’s width-seven recurrence conjecture for bounded-displacement derangements

[alphaXiv v1](https://www.alphaxiv.org/abs/2611.width-seven-derangements-recurrencev1) · [DOI 10.5281/zenodo.25615492](https://doi.org/10.5281/zenodo.25615492)

[Journal-format PDF](bounded-displacement-recurrence-orders.pdf) · [LaTeX source](bounded-displacement-recurrence-orders.tex)

[arXiv-format PDF](arxiv/bounded-displacement-recurrence-orders.pdf) · [arXiv LaTeX source](arxiv/bounded-displacement-recurrence-orders.tex)

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

Let $a_k(n)$ count the permutations $\pi$ of $\{1,\ldots,n\}$ satisfying $1\leq |\pi(i)-i|\leq k$ for every $i$, and set $a_k(0)=1$. In 2015 Václav Kotesovec conjectured that the recurrence order of column $k$ is $d_k=(\binom{2k}{k}+2^k)/2$. His width-six entry gives a recurrence of order 494. The entries for widths seven through nine identify their orders as conjectural. [OEIS A259776](https://oeis.org/A259776) · [Width six](https://oeis.org/A259779) · [Width seven](https://oeis.org/A259780) · [Width eight](https://oeis.org/A259781) · [Width nine](https://oeis.org/A259782)

**Width-seven theorem.** For OEIS A259780, the least order of a homogeneous constant-coefficient rational recurrence is **1,780**. A monic recurrence of this order holds from index zero, and every recurrence that starts at an arbitrary finite index has order at least 1,780. Lean 4.33.1 proves both claims for the actual permutation counts, including the identification of the 3,561-term certificate. [Kotesovec’s width-seven entry](https://oeis.org/A259780) · [Kernel-verified theorem](https://github.com/cole-dexter/research/blob/fe8776954d1a3241a41415ef3e887142ca6f1a02/proofs/BoundedDisplacementMinimalSeven.lean#L26)

## Upper bound

The sequence is the permanent of the open symmetric Toeplitz matrix with ones on offsets $\pm1,\ldots,\pm k$ and zeros elsewhere. Alekseyev and Khomovsky prove the upper bound $d_k$ for every such symmetric band, including this specialization. [Alekseyev and Khomovsky, Theorem 5.2](https://arxiv.org/abs/2609.23224)

For completeness, reveal equally many rows and columns together. Record which of the last $k$ row and column positions have not yet been matched. These two subsets have equal cardinality. Each new row can match an available old column or remain unmatched, and the new column has the analogous choice of old row. A vertex at distance $k$ must be matched before it leaves the available window. Each perfect matching uniquely determines these choices. The count of walks from the empty state back to itself after $n$ steps is therefore $a_k(n)$.

Transposition swaps the unmatched row and column subsets and preserves the multiplicity of each move. For a pair of cardinality $j$, the quotient state is an unordered pair of $j$-subsets of a $k$-set, allowing repetition. There are $\binom{2k}{k}$ ordered states by Vandermonde’s identity and $2^k$ fixed by transposition. Thus the quotient has exactly $d_k$ states. Sum the multiplicities from either representative of a source orbit into each target orbit. The resulting integer matrix has the same empty-to-empty walk counts. Its monic characteristic polynomial gives a recurrence of degree $d_k$ valid for every $n\geq 0$.

Lean verifies the paired transfer, its orbit count and the bijection between its walks and bounded-displacement permutations. Given a permutation, the unmatched old rows at each cut are those whose partners lie beyond the cut. Applying the same construction to the inverse gives the unmatched columns. Conversely, recording the partner of each row when the later of its two vertices is revealed recovers the permutation. The theorem `derangement_integral_recurrence` applies Cayley–Hamilton to this quotient and proves the all-width bound directly for $a_k(n)$. [Quotient transfer and orbit count](../proofs/BoundedDisplacementPaired.lean) · [Matching bijection and recurrence](../proofs/BoundedDisplacementMatching.lean)

## An invertible transfer

A second transfer reveals one row at a time. Before row $i$, encode occupied columns in $[i-k,i+k-1]$ as a bit mask, with the oldest column at the low end. Start with the low $k$ bits set, treating nonpositive columns as unavailable. Append a free position on the right, select a free position other than the central one, require the low bit to be set, then discard the low bit. The mask retains exactly $k$ occupied positions. Returning to the initial mask after $n$ moves uses columns $1$ through $n$ exactly once and uses no larger column. This identifies the walk count with $a_k(n)$.

Lean proves this bijection for every order $n$ and width $k$, including zero. Using zero-based rows, the file labels an offset choice in row $i$ by $j_i\in\{0,\ldots,2k\}$. The chosen absolute column is $i+j_i$, with the first $k$ columns reserved as initial padding. The theorem `rowMask_bit` says that bit $h$ before row $i$ is set precisely when $i+h<k$ or an earlier row selected $i+h$. Fresh choices therefore give distinct columns, and the final mask bounds all genuine column labels by $k+n-1$. Subtracting $k$ gives the permutation. In the reverse direction a permutation $\pi$ selects offset $k+\pi(i)-i$. The displacement bound ensures that the preimage of any column leaving the window has already appeared. The two maps are inverse, and `row_transfer_count_eq_derangement_count` gives the equality of finite cardinalities. The explicit natural-number recurrence sums over the legal first letters and applies the updated mask to the remaining rows. The theorem `transferCount_eq_derangements` proves that its boundary-to-boundary value equals the same permutation count. [Bitmask walk theorem](../proofs/BoundedDisplacementWalks.lean) · [Natural-number transfer](../proofs/BoundedDisplacementDP.lean)

Sort source masks by their low bit and destination masks by their high bit. A source with low bit zero must select that position and reaches a distinct destination with high bit zero. This correspondence is bijective by shifting the destination back. From a source with low bit one, selecting the appended position gives a bijection to destinations with high bit one. All other moves lead to destinations with high bit zero. The matrix is block triangular with permutation matrices on its diagonal, so it has determinant $\pm1$.

The characteristic recurrence of this matrix has a nonzero constant coefficient. It holds for any linear combination of shifts of $a_k$. Consequently the residual of an eventual recurrence that vanishes for all large indices also vanishes at each earlier index, by backward substitution.

## Lower bound

Work over $\mathbb F_{65521}$ with $s_i=a_k(i+1)$ reduced modulo the prime. Write $d=d_k$ and $S(x)=\sum_{i=0}^{2d-1}s_i x^i$. The attached residue polynomials satisfy

$$Q S\equiv P\pmod{x^{2d}},\qquad \deg Q=d,\quad \deg P<d,\quad Q(0)=1,\quad \gcd(P,Q)=1.$$

Suppose the $d$ by $d$ Hankel matrix $H_{ij}=s_{i+j}$, indexed from zero, had a nonzero null vector $r$. Put $R(x)=\sum_{j=0}^{d-1}r_j x^{d-1-j}$. The coefficients of $RS$ at degrees $d-1$ through $2d-2$ vanish. Thus $RS\equiv T\pmod{x^{2d-1}}$ for a polynomial of degree at most $d-2$. Multiplying by $Q$ gives $RP\equiv QT\pmod{x^{2d-1}}$. Both sides have degree at most $2d-2$, so they are identical. Coprimality would then force $Q$ to divide $R$, contrary to $0\leq\deg R<d$.

The determinant of the integer Hankel matrix is therefore nonzero modulo 65,521 and in particular nonzero over the rationals. A recurrence of order smaller than $d$ valid from the start would make its columns dependent. The invertible transfer extends this conclusion to eventual recurrences.

There is also a finite-field argument for allowing an arbitrary starting index. Reduce the unimodular row transfer modulo 65,521. Its state space is finite and its transition is a bijection, so its initial vector returns to itself after a positive period. The same nonsingular Hankel window therefore occurs beyond any proposed recurrence start. Its integer determinant maps to a nonzero element in the finite field and hence is nonzero over the rationals. Padding the coefficients of a smaller recurrence with zeros would give a nonzero rational vector in that window’s kernel. The Lean theorem `derangement_pade_lower_bound` carries out this deduction for the actual bounded-displacement permutation counts at every positive width. Its inputs are the polynomial certificate and an identification of its coefficients with the appropriate modular prefix. The transfer injectivity and the permutation interpretation are both proved inside Lean. [Recurrence theorem](../proofs/BoundedDisplacementOrder.lean) · [Transfer injectivity](../proofs/BoundedDisplacementInjective.lean) · [Finite-field lifting argument](../proofs/BoundedDisplacementHankel.lean)

At width seven, the Lean certificate supplies actual polynomials in $\mathbb F_{65521}[X]$. Their degrees, the divisibility $X^{3560}\mid QS-P$, and the Bézout coprimality check follow by decoding the packed arithmetic and bounding every integer convolution coefficient. A separate proof interprets each numerical transfer step lane by lane, including the compaction, all masked additions, and the four modular subtractions. [Polynomial certificate](../proofs/SevenPolynomial.lean) · [Packed transfer](../proofs/PackedSimulation.lean)

For each of the fifteen offset letters a symbolic proof recovers the unique legal source mask, when it exists. Reindexing the sums shows that each packed update is adjoint to the ordinary labeled transfer over the field. The boundary coordinate therefore agrees at every checked time with the actual permutation count. Applying the certified lower bound and the all-width monic upper bound gives the unconditional minimality theorem. A separate compilation and re-import of that theorem reported only `propext`, `Classical.choice`, and `Quot.sound`. [Predecessor proof](../proofs/PackedEdges.lean) · [Transfer equality](../proofs/PackedAdjoint.lean) · [Complete theorem](../proofs/BoundedDisplacementMinimalSeven.lean)


## Supplementary computations at widths eight and nine

Two external C++ implementations and a direct polynomial verifier give the numerical lower-bound certificates for widths eight and nine. Combined with the written Hankel and transfer argument, their least eventual rational recurrence orders are 6,563 and 24,566, respectively.

**Corollary.** At the certified widths, the minimal order is also $d_k$ for the generic symmetric banded Toeplitz permanent over its rational-function field, both with a free diagonal and with the diagonal fixed to zero. The Hankel determinant is a polynomial in the diagonal parameters and is nonzero at our integer specialization. The same state-space upper bound applies to both families.

### Finite certificates

The two term generators encode distinct transfer systems. Each reproduced every term used in the certificates. The independent C++ verifier checked the truncated product by convolution and coprimality by the Euclidean algorithm. Berlekamp–Massey was used to propose coefficients. The lower-bound argument uses the checked identities. The files give finite-field certificates for the recurrence orders over $\mathbb Q$.

| Width | Terms from $a_k(0)$ | Degree of $P$ | Degree of $Q$ | Leading coefficient of $Q$ | Last nonzero Euclidean remainder |
|---:|---:|---:|---:|---:|---:|
| 7 | 3,561 | 1,779 | 1,780 | 1 | 65,128 |
| 8 | 13,127 | 6,562 | 6,563 | 65,520 | 48,484 |
| 9 | 49,133 | 24,565 | 24,566 | 65,520 | 19,044 |

At width seven, direct elimination gives $\det H\equiv 38{,}307\pmod{65{,}521}$. The generated residues agree with every entry in the published b-files, through index 1,000 for widths seven and eight and through index 300 for width nine. Verification instructions and the boundaries of the Lean proof accompany the certificates. [Verification note](../notes/bounded-displacement-recurrence-orders.md) · [Width-seven b-file](https://oeis.org/A259780/b259780.txt) · [Width-eight b-file](https://oeis.org/A259781/b259781.txt) · [Width-nine b-file](https://oeis.org/A259782/b259782.txt)
