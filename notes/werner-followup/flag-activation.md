# Two-qutrit activators and the single-filter test

Cole Dexter and GPT 6.2 Astra

The [local-flag reduction](local-flag.md) produces a positive operator by filtering three specified Werner copies. This note examines what happens if this physical constraint is weakened to positivity and one-copy undistillability. It gives two rational activators for a fourth, endpoint Werner state. A quantitative test separates the first helper from every single three-copy filter. Whether the second helper can be produced by such a filter remains open.

## Earlier endpoint activation

Write $F$ for swap, $\Omega=\sum_{i=0}^2|ii\rangle$, and $\Gamma$ for partial transpose on Bob. The qutrit endpoint state is $W=(I-F/2)/(15/2)$, so $W^\Gamma=H/(15/2)$ with $H=I-|\Omega\rangle\langle\Omega|/2$. Shor, Smolin and Terhal already proved that a two-qutrit PPT helper activates this exact state. Their Eqs. (8)–(10) use the Pent unextendible-product-basis state $\sigma$ and a Werner parameter $\lambda$ whose value $2$ gives $W$. Their Eq. (14) gives a Schmidt-rank-two vector, and Eqs. (17)–(18) give a strictly negative product test on an interval containing $2$. The activation statement is unconditional. [Shor, Smolin and Terhal, *Phys. Rev. Lett.* **86**, 2681 (2001)](https://doi.org/10.1103/PhysRevLett.86.2681) · [Equations in the preprint](https://arxiv.org/abs/quant-ph/0010054)

Their example also implies the existence of full-rank NPT helpers with a strictly positive one-copy margin. The five real, orthogonal Pent product kets lie in $\ker\sigma=\ker\sigma^\Gamma$. The normalized sum $v$ of the first three has Schmidt rank three because the three vectors on each side have noncollinear planar coordinates and share a nonzero third coordinate before normalization. If $s_1\ge s_2\ge s_3>0$ are the Schmidt coefficients, choose $1<c<1/(s_1^2+s_2^2)$ and put $Z=I-c|v\rangle\langle v|$. On unit vectors of Schmidt rank at most two, $Z$ is bounded below by $1-c(s_1^2+s_2^2)>0$, by the singular-value overlap bound. Also $Z^\Gamma\succeq(1-cs_1^2)I>0$ by the pure-state partial-transpose spectrum. For sufficiently small $\epsilon>0$, normalize $\sigma+\epsilon Z^\Gamma$ to get the desired helper. Its partial transpose is negative on $v$, positive with a uniform margin on the rank-two test vectors, and the same strict joint activation survives by continuity. All statements of undistillability for the NPT helpers below likewise concern a **single copy**.

## An exact flag-shaped test

Use $Q=|1\rangle\langle1|+|2\rangle\langle2|$, $v=|00\rangle$, $z=|11\rangle+|22\rangle$, and
$$T=|v\rangle\langle v|+Q\otimes Q-|v+z\rangle\langle v+z|/2.$$
For a helper $R/\operatorname{Tr}R$ put $S=R^\Gamma$. Across the combined Alice–Bob cut choose the vector
$$\Psi=|00\rangle_A|00\rangle_B+
       (|11\rangle+|22\rangle)_A(|11\rangle+|22\rangle)_B.$$
It has Schmidt rank two and squared norm five. Contracting $I$ on the first pair contributes the diagonal operator $|v\rangle\langle v|+Q\otimes Q$ on the second pair. Contracting $|\Omega\rangle\langle\Omega|$ contributes $|v+z\rangle\langle v+z|$. The normalized product expectation is accordingly $\operatorname{Tr}(ST)/(5(15/2)\operatorname{Tr}R)$.

Let $M=I-|v\rangle\langle v|-Q\otimes Q$. Both examples have the form
$$
S=g|v\rangle\langle v|+\beta Q\otimes Q+r|z\rangle\langle z|
  +\theta(|v\rangle\langle z|+|z\rangle\langle v|)+LM+\eta I.
$$

| Helper | $g$ | $\beta$ | $r$ | $\theta$ | $L$ | $\eta$ | $\operatorname{Tr}R$ | $\operatorname{Tr}(ST)$ | Normalized activation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First | $8$ | $1$ | $1$ | $15/4$ | $4$ | $1/8$ | $249/8$ | $-1/16$ | $-1/18675$ |
| Second | $20/3$ | $1$ | $2/3$ | $13/4$ | $5$ | $0$ | $32$ | $-1/6$ | $-1/7200$ |

Indeed $\operatorname{Tr}(ST)=g/2+3\beta-2\theta+7\eta/2$. The five sectors for $R$ are $00$, the symmetric mixed pairs $(|0i\rangle+|i0\rangle)/\sqrt2$, the symmetric subspace of $Q\otimes Q$, the antisymmetric mixed pairs, and the singlet of $Q\otimes Q$, in that order. Partial transpose gives eigenvalues $g,L+\theta,\beta+r,L-\theta,\beta-r$, each increased by $\eta$. They are all positive for both helpers. In the orthonormal basis $v,z/\sqrt2$ the determinant of the compression of $S$ is $(g+\eta)(\beta+2r+\eta)-2\theta^2$. Its values $-175/64$ and $-401/72$ certify NPT.

**One-copy test.** Represent a test vector by its coefficient matrix
$X=\left(\begin{smallmatrix}u&p\\q&D\end{smallmatrix}\right)$ with a $2\times2$ block $D$. Let $a=|u|$, $t=|\operatorname{Tr}D|$, and $d\ge b\ge0$ be the singular values of $D$. Rank at most two implies $u\det D=p\operatorname{adj}(D)q$. As $\|\operatorname{adj}D\|_{\rm op}=d$, cancellation gives $ab\le\|p\|\|q\|$ when $d>0$, and the same bound is immediate for $d=0$. The trace norm gives $t\le d+b$ and $d\ge b$, hence $d\ge|t-b|$. Write $A=\beta+r$. Omitting the positive term $\eta\|X\|_F^2$, the quadratic form of $S$ is bounded below by
$$
\begin{aligned}
 &g a^2+\beta((t-b)^2+b^2)+r t^2-2\theta at+2Lab\\
 ={}& A\left(t-\frac{\theta a+\beta b}{A}\right)^2
 +\left(g-\frac{\theta^2}{A}\right)a^2
 +\left(2\beta-\frac{\beta^2}{A}\right)b^2
 +\left(2L-\frac{2\theta\beta}{A}\right)ab.
\end{aligned}
$$
The last three coefficients are $(31/32,3/2,17/4)$ and $(79/240,7/5,61/10)$, respectively. Equality would force $a=b=t=0$, leaving the original form with $\beta\|D\|_F^2+L(\|p\|^2+\|q\|^2)$. Thus both cases give a strictly positive minimum on the compact unit rank-at-most-two set. For the first helper, $\eta$ alone gives the explicit normalized one-copy margin $\eta/\operatorname{Tr}R=1/249$.

## A test for single physical filters

For a single filtered $K=(I-F/2)^{\otimes3}$ set $Y=(A\otimes B)^*K(A\otimes B)$, with maps from the logical qutrit into the three physical qutrits. Arbitrary positive normalization can be absorbed into a filter. Restrict the two domains to $Q$ and set $P=A^*A$, $N=B^*B$ on this logical qubit. Then $Y\succeq P\otimes N/8$ on $Q\otimes Q$. On a product input $x\otimes y$, the upper bound is the expectation of $P\otimes N$ because partial transpose on Bob replaces $K$ by $H^{\otimes3}$ and conjugates the physical Bob vector. Every eigenvalue of $H^{\otimes3}$ is at most one.

Let $s=(|12\rangle-|21\rangle)/\sqrt2$ be the logical singlet and put
$m(Y)=\min_{\|u\|=1,\ u\in Q}\langle u,u|Y|u,u\rangle$. Write $\lambda_1,\lambda_2$ for the eigenvalues of $P$ and $N_{ii}$ in the same orthonormal basis. A common change of qubit basis multiplies $s$ by the determinant phase. The product upper bound therefore gives $\lambda_iN_{ii}\ge m(Y)$, and
$$
\langle s|P\otimes N|s\rangle
 =\tfrac12(\lambda_1N_{22}+\lambda_2N_{11})
 \ge\sqrt{\lambda_1\lambda_2 N_{11}N_{22}}\ge m(Y).
$$
In particular $m(Y)\le8\langle s|Y|s\rangle$. The first helper has $m(R)=17/8$ and $\langle s|R|s\rangle=1/8$. Each expectation, and the minimum of the product expectations, is 1-Lipschitz in operator norm. Thus the unnormalized distance to every single filter is at least $(17/8-8/8)/9=1/8$. After normalization the distance is at least **$1/249$**, which also excludes limits of single filters.

The first helper nevertheless satisfies $G\otimes G/8\preceq R\preceq27G\otimes G/8$ with $G=\operatorname{diag}(5/2,1,1)$, the usual bounds from the extreme eigenvalues of $K$. The second helper satisfies the stronger $G\otimes G/8\preceq R\preceq G\otimes G$ with $G=\operatorname{diag}(6,3/2,3/2)$. Its $m(R)=5/3$ and its singlet expectation is $1/3$, so it passes the single-filter test. These inequalities follow sector by sector from the displayed spectrum. Whether the second helper equals a product-filter compression of the three physical copies requires further conditions.

## Mixtures and common-unitary averages

A mixture of two physical single-filter outputs can violate the singlet inequality. Both $|11\rangle\langle11|$ and $|22\rangle\langle22|$ are available using rank-one local filters into the distinct physical words $000$ and $111$, whose product has $K$-expectation one. Their equal mixture has $m=1/4$ and singlet expectation zero. Averaging over a common Haar qubit unitary gives $P_{\rm sym,Q}/3$, for which $m=1/3$ and the singlet expectation remains zero.

The first helper also passes an operator-order test in which the product metric may be a sum of products. With $u$ Haar on the unit sphere of $Q$, set $w=\sqrt3(|0\rangle+u)$ and define the separable positive operator
$$D=I/2+\mathbb E\,|w,w\rangle\langle w,w|.$$
Averaging the scalar phase removes terms of unequal degree in $u$. The averages on one qubit and on its symmetric square are $I_Q/2$ and $P_{\rm sym,Q}/3$. In the five sectors above the eigenvalues of $D$ are $(19/2,19/2,7/2,1/2,1/2)$, giving $R\preceq D\preceq8R$. Existence of this separable metric leaves membership in the convex hull of actual filtered $K$ operators undecided. Such membership for either activating helper would imply a negative physical flag example, by linearity of $\operatorname{Tr}(R^\Gamma T)$.

The standard-library checker reconstructs both rational matrices and their partial transposes, verifies the full spectra on explicit bases, checks the quadratic identities by polarization, and reproduces the signs, normalized margins and metric bounds. Run `python3 checks/four-copy-werner/local-flag/activation.py` from the repository root. [Exact checker](../../checks/four-copy-werner/local-flag/activation.py)
