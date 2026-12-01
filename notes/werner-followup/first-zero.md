# Necessary conditions at the first loss of four-copy positivity

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $\Omega_3=\sum_{a=0}^2 |aa\rangle$ be unnormalized and let $M(t)=(I-t|\Omega_3\rangle\langle\Omega_3|)^{\otimes4}$. Write $q_t(C)=\langle\operatorname{vec} C,M(t)\operatorname{vec} C\rangle$, where $C$ is the coefficient matrix across the two parties. Suppose that $1/3<t<1/2$, that $q_t$ is nonnegative on every matrix of rank at most two, and that $q_t(C)=0$ for such a matrix with $\|C\|_F=1$. Failure at the four-copy endpoint would give a parameter and a matrix of this kind. The conditions below constrain its Schmidt coefficients, its eight local marginals, its right and left supports, and its endpoint expectation. [Tomar, Theorem 6.3](https://www.mefyi.com/papers/werner-endpoint-inequality/)

For completeness, positivity is strict on nonzero rank-two-or-less matrices at $t=1/3$. The local factor there projects onto the traceless matrices. The kernel $K_n$ of its $n$-fold tensor power is the sum of the tensor subspaces with a scalar identity in at least one site. We show by induction that every nonzero member of $K_n$ has rank at least three. This holds for $K_1=\mathbb C I_3$. In any orthonormal basis on the first site, every off-diagonal block of $X\in K_n$ lies in $K_{n-1}$ and has rank at most $\operatorname{rank}X$. If $\operatorname{rank}X\le2$, these blocks vanish by induction. Thus $X$ is block diagonal in every first-site basis. It commutes with all first-site projections and hence has the form $I_3\otimes Y$, forcing $X=0$. Together with ordinary positive definiteness for $t<1/3$, this gives the strict lower endpoint used above. The existing numerical certificate and spectral comparison place an unrestricted qutrit first loss above $0.49791143285$. [Certified interval](../four-copy-werner-margin.md)

## Centered projections

For any one-sided left operator $D$, the path $(I+sD)C$ has rank at most two for every complex $s$. Nonnegativity and vanishing at $s=0$ imply $\langle\operatorname{vec}(DC),M(t)\operatorname{vec} C\rangle=0$, by taking real and imaginary variations. The right-sided statement follows from $C(I+sD)$. All eigenvalues of $M(t)$ are powers of $1-3t\in(-1/2,0)$, including the zeroth power, so $M(t)\preceq I$.

Let $P$ be any orthogonal projection on the left and put $p=\|PC\|_F^2$. Centering at $p$ gives

$$q_t(PC)=q_t((P-pI)C)\le\|(P-pI)C\|_F^2=p(1-p).$$

The same bound holds on the right with $p=\|CP\|_F^2$. In particular, whenever $q_t(PC)\ge m\|PC\|_F^2$ for $0\le m\le1$, its weight is $p\le1-m$. This implication also holds when $p=0$.

The normalized minimum on rank-one matrices is $(1-t)^4$. Vectorization gives a product vector across the parties. Partial transposition of its product-state projector conjugates the second local vector and expresses its expectation as one for $(I-tF)^{\otimes4}$, where $F$ swaps the two local qutrits. Its smallest eigenvalue is $(1-t)^4$, attained by equal real product directions on the two sides. Thus $C$ has rank two. Projecting onto each of its two left Schmidt directions gives, for both squared singular values,

$$(1-t)^4\le \sigma_j(C)^2\le1-(1-t)^4.$$

## A local spectral floor and filter variance

Put $b(t)=(1-2t)(1-t)^3$ and $h(t)=4t(1+2t^2)/3$. The partition comparison gives the following homogeneous inequality for every rank-at-most-two $X$. [Sharp four-copy comparison](sharp-curve.md)

$$q_t(X)\ge b(t)\|X\|_F^2+h(t)q_{1/2}(X).$$

If $X$ has support in a plane on a single qutrit on either side, the endpoint copy-removal lemma and three-copy endpoint positivity give $q_{1/2}(X)\ge0$. Thus the normalized margin on every such class is at least $b(t)$. [Tomar, Lemma 6.1](https://www.mefyi.com/papers/werner-endpoint-inequality/) · [MacCormack and Bao, three-copy theorem](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner)

For a fixed site $i$ let $\rho_i$ be the one-site reduction of $CC^*$. Use $P=(I-|v\rangle\langle v|)_i$ for any unit $v$. The centered projection bound gives $1-\langle v,\rho_i v\rangle=\|PC\|_F^2\le1-b(t)$. The right-sided argument applies to the reductions of $C^*C$. All eight one-qutrit marginals therefore satisfy

$$\rho_i\succeq b(t) I_3.$$

For a linear filter $L$ on site $i$, the first variation gives $q_t(L_i C)=q_t((L-\lambda I)_i C)$ for every complex $\lambda$. Choose an eigenvalue of $L$, so that $L-\lambda I$ has range of dimension at most two. The local margin then bounds the last expression from below by $b(t)\|(L-\lambda I)_i C\|_F^2$. Minimizing this squared norm over all complex shifts gives

$$q_t(L_i C)\ge b(t)\bigl(\operatorname{Tr}(L^*L\rho_i)-|\operatorname{Tr}(L\rho_i)|^2\bigr).$$

For $\operatorname{Tr}L=0$, the minimum is at least $\lambda_{\min}(\rho_i)\min_\lambda\|L-\lambda I\|_F^2=\lambda_{\min}(\rho_i)\|L\|_F^2$. Hence on the traceless filters $q_t(L_i C)\ge b(t)^2\|L\|_F^2$. The same quadratic lower bound holds for right filters by applying the argument to $C^*$, since adjoint preserves $q_t$. Mishra and Senthilkumar had established that the kernel on local filters consists exactly of the scalars. [Mishra and Senthilkumar, Proposition 7 and its corollary](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/compression-notes/NOTES.md#L352)

## Separation of the two supports and exclusion of balanced codes

If $X$ and $X^*$ have ranges in a common plane, Tomar's four-copy theorem gives $q_{1/2}(X)\ge0$. The partition comparison yields $q_t(X)\ge b(t)\|X\|_F^2$. This margin is attained by $X=(\Pi_2/\sqrt2)\otimes(|0\rangle\langle0|)^{\otimes3}$, with $\Pi_2$ the projection onto the first two standard basis vectors. Its four factors give $1-2t$ and three copies of $1-t$. [Tomar, Theorem 8.1](https://www.mefyi.com/papers/werner-endpoint-inequality/) · [Sharp four-copy comparison](sharp-curve.md)

Take $P$ projecting onto $\operatorname{ran}C$. Both $CP$ and its adjoint have range in this plane. Applying the right centered bound to $CP$ gives

$$\|C(I-P)\|_F^2\ge b(t),\qquad |\operatorname{Tr} C|^2\le2(1-b(t)).$$

Here $\operatorname{Tr} C=\operatorname{Tr}(CP)$ since $PC=C$, and Cauchy–Schwarz against the rank-two projection $P$ bounds its square by $2\|CP\|_F^2$. Interchanging $C$ and $C^*$ gives the other direction of support separation.

Let $Q$ be any four-qutrit subspace in which every unit vector has one-site marginals $I_3/3$. For the normalized one-site Bell projectors $B_i=|\Omega_3\rangle\langle\Omega_3|_i/3$, the sector with $j$ Bell hits has eigenvalue $(1-3t)^j\ge1-3tj$. Thus $M(t)\succeq I-3t\sum_i B_i$. One-sided compression to $Q$ sends each $B_i$ to $I/9$ by polarization of the marginal identity. The compressed margin is at least $1-4t/3$. Centering on the left and right gives $\|P_Q C\|_F^2,\|CP_Q\|_F^2\le4t/3<2/3$. [One-uniform code compression](marginals-and-planes.md)

## Slope and endpoint deficit

Fix the same normalized $C$ and write $f(s)=q_s(C)$. Let $r(s)$ be the mean of the four expectations obtained by replacing a single factor $I-s|\Omega_3\rangle\langle\Omega_3|$ by the identity. Multiaffinity gives $s f'(s)=4(f(s)-r(s))$. On expanding in the two local product bases at the omitted site, each expectation is a sum of three-copy forms of submatrices of $C$. Their ranks are at most two and their squared norms sum to one. The sharp three-copy minimum gives $r(s)\ge\mu_3(s)=(1-2s)(1-s)^2$ throughout $t\le s\le1/2$. In particular the crossing has strictly negative slope,

$$f'(t)\le-\frac{4}{t}(1-2t)(1-t)^2<0.$$

This sign and its magnitude use the three-copy result alone. [MacCormack and Bao, sharp minimum](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner)

Integrating $(f(s)/s^4)'=-4r(s)/s^5$ gives $f(t)\ge(2t)^4 f(1/2)+L(t)$, where

$$L(t)=4t^4\int_t^{1/2}\frac{(1-2s)(1-s)^2}{s^5}\,ds=(1-2t)^2(1-4t/3+2t^2/3).$$

Together with the partition comparison, the first zero must obey

$$q_{1/2}(C)\le-\max\!\left\{\frac{b(t)}{h(t)},\frac{L(t)}{(2t)^4}\right\}<0.$$

Determining whether any rank-two matrix can satisfy all these conditions and attain a first zero remains open.

## The first loss of the product value precedes the first zero

Suppose there is a strictly negative endpoint witness. Write $D_t(C)=q_t(C)-m(t)$ for a unit test. Let $s$ be the infimum of the parameters at which some test has $D_t(C)<0$. The sharp-curve comparison makes $D_t(C)/a(t)$ nonincreasing for each fixed $C$. Strict endpoint negativity and continuity give $s<1/2$. Every violating unit test lies outside the radius-$0.031$ core neighborhood. The complement of the open neighborhood is compact, and at $0.487$ every one of its points has $D_t(C)>0$. Uniform continuity gives $s>0.487$. Taking a convergent subsequence of violating tests gives a noncore $C_*$ at $s$ with $D_s(C_*)=0$. Since every test has $q_s(C)\ge m(s)>0$, compactness shows that the first zero of the unrestricted minimum lies strictly later.

The fixed test $C_*$ crosses the product value transversely. In the four-term partition identity for $D_t/a(t)$, all three ratios $b/a,c/a,e/a$ have strictly negative derivative at every interior parameter. At least one of $Q_{22}(C_*)$ and $Q_4(C_*)$ is positive. Otherwise the zero-cut rigidity argument makes $C_*$ a core. Hence $D_s'(C_*)<0$. The optimal-value curve equals $m$ to the left of $s$, while its right upper derivative at $s$ is strictly less than $m'(s)$. This forces a change of minimizer away from the product cores before any actual loss of positivity. [Partition comparison and equality classification](sharp-curve.md) · [Neighborhood through the endpoint](uniform-core-neighborhood.md)
