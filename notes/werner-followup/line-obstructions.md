# Limits of single-line reductions for the four-copy Werner endpoint

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

For a four-qutrit coefficient matrix $C$, let $q_4(C)$ be the expectation of $(I-|\Omega\rangle\langle\Omega|/2)^{\otimes4}$ on its vectorization, with $|\Omega\rangle=\sum_{t=0}^2|tt\rangle$. Decode each laboratory as a collective qutrit $L$ and three residual qutrits $R$. The known inequality $q_4(T\otimes xy^*)\ge0$ allows an arbitrary collective matrix of rank at most two while the residual dyad stays fixed. For a general physical rank-two matrix the nine residual coefficients in $C=\sum_{a,b}X^aZ^b\otimes S_{a,b}$ can differ. We give two obstructions to reducing this larger problem to a single affine line in the charge plane $\mathbb F_3^2$. The sign of the unrestricted endpoint remains open. [Collective-factor theorem](collective-product.md) · [Four-copy endpoint](../four-copy-werner.md)

## Physical-site filters

The projective variety of complex $m\times n$ matrices of rank at most two has dimension $2(m+n-2)-1$, by factoring a rank-two matrix through $\mathbb C^2$ modulo a change of basis in that space. The physical variety therefore has dimension **319**. On a single affine line, a collective Clifford basis change gives a block shift $\sum_t |t+a\rangle\langle t|\otimes D_t$, with $\sum_t\operatorname{rank}D_t=\operatorname{rank}C$. A rank-two block has projective dimension 103. Two independently scaled rank-one blocks have joint projective dimension $2(27+27-1)-1=105$. The twelve lines and the occupied block positions give only finitely many choices. [Block coordinates](charge-pairs.md#arbitrary-residual-matrices-on-a-full-line)

Independent invertible filters on the four physical qutrits of each laboratory have complex dimension $8\dim GL_3=72$. Hence the Zariski closure of their images of the rank-two single-line matrices has dimension **at most 177**. Here left and right invertible factors range independently, so either matrix-transpose convention gives the same set. If a strictly negative physical test exists, negativity is open in the rank-two locus. A proper complex algebraic subset cannot contain that open set.

A singular physical-site filter has output supported in a subspace of dimension at most two at one laboratory on one site. In bases adapted to this subspace, the one-sided compression of that site's endpoint has a $2\times2$ summand $I-|\Omega_2\rangle\langle\Omega_2|/2$ and a product summand on the third level opposite it. The former is three times the $U\otimes\overline U$ twirl of $|01\rangle\langle01|$ over $U(2)$, by irreducibility on the traceless qubit matrices. Both summands are separable, and a further compression deals with dimension one. Contraction against each local product term preserves the Schmidt-rank upper bound of two on the remaining three sites. Tomar's three-copy endpoint theorem therefore gives nonnegative output. Together with the dimension bound this proves that, if negative tests exist, some cannot be transformed into a negative single-line test by physical-site filters. A variational argument that selects a different witness remains possible. [Tomar, Theorem 1.1](https://doi.org/10.5281/zenodo.23992387)

There is also an explicit obstruction in every simultaneous physical local unitary frame. In the order $0000,1100,0110,1010,0221,2222$, denote the six words by $w_0,\ldots,w_5$ and set
$$
 u=\frac1{\sqrt{1365}}\sum_{j=0}^5 2^j |w_j\rangle,
 \qquad C=|u\rangle\langle u|+\tfrac12|0001\rangle\langle0001|.
$$
The words have pairwise distance at least two and every site uses all three symbols. Each one-site marginal of $u$ is diagonal with distinct positive eigenvalues, since its three diagonal entries are disjoint nonempty sums of distinct powers of four. A charge line is a level set of conjugation by a nonidentity collective Weyl, a product of four nonidentity physical Weyls. Thus single-line support in simultaneous local frames would make $C$ an eigenoperator of conjugation by a product of four locally conjugated Weyls. Its positive trace forces the conjugation eigenvalue to one. The simple top eigenline $\mathbb Cu$ is then invariant. Each local factor commutes with the corresponding simple marginal, so is diagonal. Up to a scalar, its phases have exponents $t\mapsto a_i t+b_i$ with $a_i\ne0$ in $\mathbb F_3$, since every permutation of three symbols is affine. Constancy of the total phase on the first four words forces $a_1+a_2=a_2+a_3=a_1+a_3=0$, which implies $a_1=0$. The normalized physical energy of this example is positive, $37853369/149058000$.

## A separator after full Bell dephasing

For any physical rank-at-most-two matrix supported on one fixed-frame line, each charge coefficient has rank at most two. In block-shift coordinates it is a phased sum of the $D_t$, whose ranks add to at most two. Collective Clifford conjugation permutes the charge labels, so the bound holds for each of the twelve lines.

Use $W_{a,b}=X^aZ^b$ and let $P_{a,b}$ project onto the normalized vectorization of $W_{a,b}$ on the first residual qutrit pair. In charge $(a,b)$ define an observable with residual block
$$
 H_{a,b}= I-\tfrac32 P_{a,-b}\otimes I.
$$
Vectorizing $S_{a,b}$ gives a residual bipartite vector of Schmidt rank at most two. Tracing out the other two residual pairs gives a mixture of vectors of Schmidt rank at most two, since fixing local basis entries preserves that bound. Their normalized overlap squared with a qutrit Bell vector is at most $2/3$, by Cauchy–Schwarz on the at most two singular values. Thus $H=\bigoplus_{a,b} H_{a,b}$ is nonnegative on all one-line physical tests of rank at most two.

Let $\Phi=3^{-1/2}\sum_t|t\rangle_L|t\rangle_{R_1}$ and $P_{01}=|0\rangle\langle0|+|1\rangle\langle1|$. The physical matrix described in decoded coordinates by
$$
 D=|\Phi\rangle\langle\Phi|\otimes P_{01,R_2}\otimes |0\rangle\langle0|_{R_3}
$$
has rank two. Taking the collective Weyl coefficient gives
$S_{a,b}=W_{a,-b}\otimes P_{01}\otimes |0\rangle\langle0|/9$. Every occupied block therefore has normalized $H$ expectation $-1/2$. The linear change of position coordinates sends each physical Weyl to a decoded Weyl up to phase, so $H$ is diagonal in the full physical Bell basis. The Bell probability vector of $D$ is outside the closed convex hull of the fixed-frame single-line rank-at-most-two Bell profiles. For the physical Werner observable the same $D$ gives $q_4(D)/\|D\|_F^2=1/3$. This separation addresses reductions using only Bell diagonality. [Physical and decoded Weyl coordinates](weyl-dual.md)

## Two independent residual dyads on a line

Write the two occupied physical blocks as $n_j u_j v_j^*$ with unit vectors $u_j,v_j$ and $n_j>0$, for $j=0,1$. Put $p_j=|\langle u_j,v_j\rangle|^2$. For their sum,
$$
 q_4(C)\ \ge\ \frac{(2-p_0)n_0^2+(2-p_1)n_1^2}{16}-n_0n_1 .
$$
Indeed, partial transposition gives the diagonal expectation on the product vector $u_j\otimes v_j$ against $(I-F/2)^{\otimes4}$, with $F$ the swap. The total swap has even and odd probabilities $(1+p_j)/2$ and $(1-p_j)/2$. The respective minimum eigenvalues of the tensor product are $1/16$ and $3/16$. Between distinct position blocks the residual Weyl multiplier is $(h_0+\omega h_1+\omega^2h_2)/3$ up to phase or conjugation, by the three-point Fourier transform. Each physical Bell eigenvalue $h_j$ lies in $[-1/2,1]$. The multiplier has absolute value at most $1/2$ by convexity and the eight corners of that cube. Bounding twice the cross term gives the inequality. [Charge eigenvalues](collective-product.md#from-nine-collective-charges-to-two-disks)

The $n_j$ are the singular values because the two blocks have orthogonal row and column spaces. A nonzero line offset makes each block's row and column syndromes distinct, so $p_0=p_1=0$. The inequality certifies nonnegativity when the smaller-to-larger singular-value ratio is at most $4-\sqrt{15}$ in that case and at most $8-\sqrt{63}$ in the matched case. The criterion applies with different residual dyads on the two occupied blocks.

The exact Python check reconstructs both example matrices, sums all sixteen partial-trace terms for their physical energies, computes the separator on the full decoded Bell profile, and checks the eight multiplier corners. [Standard-library replay](../../checks/four-copy-werner/dual-rank/line_obstructions.py)
