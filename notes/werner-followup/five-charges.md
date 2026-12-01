# Rank-two matrices on five collective Weyl charges

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Write a decoded four-qutrit matrix as
\(C=\sum_{s\in\mathbb F_3^2}W_s\otimes S_s\), where
\(W_{u,v}=X^u Z^v\), \(X|j\rangle=|j+1\rangle\) and
\(Z|j\rangle=\omega^j|j\rangle\) for \(\omega=e^{2\pi i/3}\).
Assume \(\operatorname{rank}C\le2\) and exactly five \(S_s\) are nonzero.
The residual range is the span of the column spaces of all \(S_s\); the
residual corange is the analogous span of their row spaces. A *dyad* is a
nonzero matrix of rank one.

**Classification.** If the support contains two full affine lines, every
coefficient away from their intersection is a dyad. If both residual support
dimensions exceed one, they are exactly \((2,2)\). Up to a change of
logical Weyl coordinates the matrix is then
\[
  C=|f\rangle\langle f|\otimes S+|k\rangle\langle k|\otimes R,
\]
where \(f\) is a Fourier basis vector, \(k\) is a position basis vector,
and \(S,R\) are dyads with independent ranges and independent coranges.
Every such choice gives a rank-two example. The two logical projectors
have precisely one charge in common.

If the support contains just one full line, the two other points lie on a
parallel line. When the two corresponding coefficients are linearly
independent, one residual support has dimension one and the other has
dimension two. When they are proportional, either the matrix factors as a
logical matrix times a residual dyad or its full-line component has rank
at most two and the two other charges contribute nonnegative energy.

These are the only patterns. A five-point set with no full line would have
at most two unordered pairs in each of the four directions, whereas it has
ten pairs. Outside a given full line, two points either lie on a parallel
line or their joining line meets the full line in its third point. A third
line could not fit into the union of two crossing lines.

We use a left logical Weyl multiplication to translate the support and a
logical Clifford conjugation to choose its directions. Direction vectors
may be negated to form a symplectic basis. These operations preserve matrix
rank and residual support dimensions. We restore the original physical
charge labels before using an energy inequality. A charge translation alone
need not preserve the Werner observable.

## One full line

Make the full line the diagonal Weyls \(I,Z,Z^2\). The logical block
matrix then has diagonal blocks \(A_i\), cyclic blocks \(B_i\) in
positions \((i+1,i)\), and zeros in the remaining positions. Indices are
modulo three. Each \(B_i\) is a Fourier evaluation of the two off-line
coefficients. Any two of these evaluations have an invertible two-by-two
coefficient matrix because the two frequencies are distinct.

Factor \(C=UV\) through a two-dimensional space and write its blocks as
\(U_iV_j\). If the two coefficients are independent, the three \(B_i\) are
nonzero, pairwise nonproportional, and span a two-dimensional space. Every
\(U_i,V_j\) is nonzero. From \(U_iV_{i+1}=0\), each has rank one.
The range of \(B_i\) is therefore the range of \(U_{i+1}\) and its row
space is the row space of \(V_i\). Two independent dyads whose span
contains a third nonproportional dyad must share a range or a corange.
Indeed, if both pairs of factors were independent, a combination using
both terms would have rank two. The common factor propagates to every
block row or every block column. The span of the complementary factors
has dimension two, since the three \(B_i\) span a plane.

If the coefficients are proportional then \(B_i\) are scalar multiples
of a single matrix \(S\). When all three are nonzero the same forbidden
block argument forces each \(U_i,V_j\) to have rank one. Their respective
ranges and coranges agree with those of \(S\), so \(C=L\otimes S\)
with \(S\) a dyad. Otherwise exactly one \(B_i\) vanishes. A cyclic
relabeling makes the block matrix triangular, giving
\(\operatorname{rank}(\bigoplus_i A_i)\le\operatorname{rank}C\).
If the vanishing block is \(B_2\), the submatrix with rows \(1,2\)
and columns \(0,1\) is block triangular with diagonal \(B_0,B_1\).
Thus \(2\operatorname{rank}S\le2\). The two off-line Fourier coefficients
have equal magnitudes because one evaluation vanishes. Restoring the
physical labels preserves these magnitudes, and the two-charge bound gives
nonnegative energy on their common dyad. The full-line component and the
two-charge component have disjoint charges, so their energies add.
The factored branch has nonnegative energy by the logical-factor theorem.
[Two-charge bounds](charge-pairs.md) · [Logical-factor theorem](collective-product.md)

## Two crossing lines

Translate the intersection to the origin and take the lines to be the two
coordinate axes. The diagonal blocks \(A_i\) come from the diagonal
Weyl triple. The three blocks \((i+1,i)\) equal \(S\), and the
three \((i-1,i)\) equal \(T\). These two nonzero matrices are the two
shift coefficients. If \(S\) has rank two, every \(U_i\) has full
column rank and every \(V_j\) full row rank. All the \(U_i\) have the
same range, and all the \(V_j\) the same corange, namely those of \(S\).
Restricting to these two-dimensional residual spaces makes the maps
invertible. The equalities \(U_iV_{i-1}=S\), \(U_iV_{i+1}=T\) imply
\(V_{j+2}=V_j K\), with \(K=S^{-1}T\) and \(K^3=I\). This gives
\(A_i=SK^2\) for every \(i\), which would make the two noncentral
diagonal coefficients vanish. Thus \(S\) has rank one. Interchanging
the two shifts and then interchanging the two axes by Fourier conjugation
proves the same for all four arms.

If \(S,T\) have distinct ranges, every \(U_i\) is injective. Hence
each \(V_j\) has the row space of \(U_{j+1}V_j=S\), and the residual
corange has dimension one. By adjunction distinct coranges similarly give
a common residual range. It remains to consider both residual support
dimensions greater than one, so the two shifts are proportional. Write
them as \(sS,tS\) for a common dyad \(S\) and nonzero scalars.

Some \(U_k\) must have rank two, since otherwise each \(U_i\) has the
range of \(S\). Similarly some \(V_j\) must have rank two. Their indices
must agree, because every off-diagonal block has rank one. Relabel this
index as zero. Then \(A_0=U_0V_0\) has rank two and \(A_1=aS,A_2=bS\).
Both noncentral diagonal Fourier coefficients have rank one, giving
\[
 \operatorname{rank}(A_0+(\omega a+\omega^2 b)S)
 =\operatorname{rank}(A_0+(\omega^2 a+\omega b)S)=1 .
\]
The determinant of an invertible two-by-two minor of \(A_0\) is an affine
polynomial in \(\lambda\) after adding \(\lambda S\); its constant term
is nonzero. Thus at most one value of \(\lambda\) makes the full matrix
have rank at most one. This forces \(a=b\). In particular
\(R=A_0-aS\) has rank one. Since \(A_0=R+aS\) has rank two, the two
dyads have independent ranges and independent coranges.

It follows that \(C=L\otimes S+|0\rangle\langle0|\otimes R\), with
\(L=aI+sX+tX^2\). Independent changes of residual coordinates send
\(S,R\) to different diagonal coordinate dyads. Hence
\(\operatorname{rank}C=\operatorname{rank}L+1\), and \(L\) has rank
one. A circulant matrix of rank one is a scalar times a Fourier basis
projector. Absorbing that scalar in \(S\) gives the stated form.
Conversely, the two mutually unbiased projectors occupy the two lines;
their common coefficient at the intersection cannot cancel because
the dyads are independent. The same direct-sum rank calculation proves
the converse.

## Computation and remaining sign questions

The exact checker classifies all 126 five-point subsets of the affine
plane. For each of the 54 crossings it constructs a physical rank-two
matrix using independent, nonorthogonal residual dyads, extracts all nine
coefficients by the Weyl trace formula, and verifies both residual
dimensions. For the other 72 supports it checks the parallel-line
geometry and verifies one example with independent off-line coefficients
and dimensions \((1,2)\). It uses Gaussian elimination over the Eisenstein
integers and runs with the Python standard library.
[Exact checker](../../checks/four-copy-werner/dual-rank/five_charges.py)

A one-sided factor still permits different residual dyads on distinct
charges. In the two-projector family, their energy interference occurs
only at the intersection charge; its sign for arbitrary dyads remains
open. The unrestricted rank-two endpoint also remains open.
