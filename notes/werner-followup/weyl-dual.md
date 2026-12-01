# Sharp dual norms in the global Weyl charge sectors

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

On four qutrit sites let $P_i$ be the normalized Alice–Bob Bell projector at site $i$, acting on vectorized matrices. Put $M=\prod_i(I-3P_i/2)$, $B=I-M$ and $K_4=\operatorname{ran}B$. For a nonzero $Y\in K_4$, let $R(Y)=(s_1^2+s_2^2)/\langle Y,B^+Y\rangle$ be the endpoint dual score. The following statements allow arbitrary complex matrices.

* In the trivial character of collective Weyl conjugation the maximum is $7/8$.
* In each of the eight nontrivial characters the maximum is $11/12$.
* The sharp bound remains $11/12$ assuming only that the leading left singular subspace contains a three-dimensional collective Weyl subrepresentation. The same conclusion holds with right in place of left. In particular the conclusion holds whenever $YY^*$ or $Y^*Y$ commutes with the collective Weyls.

The unrestricted dual problem also allows singular subspaces without this symmetry.

## Coordinates

Work over $\mathbb F_3$. Write $X|j\rangle=|j+1\rangle$, $Z|j\rangle=\omega^j|j\rangle$ and $\omega=e^{2\pi i/3}$. The operators $X^{\otimes4}$ and $Z^{\otimes4}$ act as a Weyl pair on a distinguished logical qutrit. In fact the following permutation identifies the physical space with $\mathbb C^3\otimes\mathbb C^{27}$. Write computational words as $(t+w_1,t+w_2,t+w_3,t-\sum w_i)$; then $t$ is the sum of the four physical coordinates. The collective Weyls act on $t$ alone.

A fixed charge $(A,C)\in\mathbb F_3^2$ specifies a common character for conjugation by the collective pair. Its matrices are $X^A Z^C\otimes S$. Write $W_{u,v}|w\rangle=\omega^{v\cdot w}|w+u\rangle$ for the residual Weyls, $u,v\in\mathbb F_3^3$. For $X^A Z^C\otimes W_{u,v}$ the four physical shift and clock labels are

$$
(a_i)=(u_1,u_2,u_3,-\textstyle\sum u_i)+A\mathbf1,\qquad
(b_i)=(v_1,v_2,v_3,0)+(C-\textstyle\sum v_i)\mathbf1 .
$$

The physical normalized Weyls form a Bell basis on vectorization. Each local Bell projector selects the local identity label. The restriction of $M$ to this charge is consequently unitarily equivalent (using normalized logical Weyl on the first qutrit) to the 729-dimensional residual Bell-diagonal matrix with entries $h(u,v)=(-1/2)^{\#\{i:a_i=b_i=0\}}$. Denote it by $M_{A,C}$.

For fixed charge the singular values of $Y=X^A Z^C\otimes S$ come in triples. Testing the largest singular value of $S$ against all unit rank-one matrices $xy^*$, and applying Cauchy–Schwarz with $B^+$, gives

$$
\sup_Y R(Y)=\frac23\left(1-\inf_{\|x\|=\|y\|=1}
   \langle xy^*,M_{A,C}(xy^*)\rangle\right).
$$

Indeed the physical test matrix $X^A Z^C\otimes xy^*$ has squared norm three and its inner product with $Y$ is three times $x^*Sy$. For each test matrix $D$ the maximizing kernel matrix in weighted duality is $BD$. Thus it suffices to find the residual minimum on product vectors in $\mathbb C^{27}\otimes\mathbb C^{27}$.

## Exact partial-transpose bounds

The residual minimum equals $-5/16$ for charge zero and $-3/8$ for every other charge. The lower bounds hold for all normalized positive-partial-transpose (PPT) states. The finite certificates and their verifier are in [the exact orbit verifier](../../checks/four-copy-werner/dual-rank/fixed_charge.py). They use rational coefficients and integer rays.

The Bell probabilities can first be realized by Bell-diagonal twirling, which preserves PPT: conjugation by all residual Weyls acts on vectorized matrices by local unitaries and dephases the operator Bell basis. We may then average the Bell probabilities over site permutations and the common action on physical labels of the subgroup of $GL(2,3)$ fixing $(A,C)$. These operations preserve both $h$ and the set of PPT states. To see this, a site permutation fixes the collective qutrit, acting by a residual change of coordinates. A determinant-one label transformation is implemented by the same one-qutrit Clifford on all four sites. For determinant minus one, compose it with basis conjugation, which negates the local clock label. In the collective and residual Weyl decomposition these transformations preserve both subsystems: equivalently their induced label map preserves the collective symplectic plane and its orthogonal complement. Thus residual Bell probabilities are permuted by local unitary or conjugate-unitary maps on the two sides. All nonzero charges are equivalent under determinant-one transformations.

For a real integer vector $z$ of length 27 put $|\widehat z\rangle=\sum_xz_x|x,-x\rangle$. Let $Q_{u,v}$ be the normalized residual Bell projector. Its partial transpose in the computational basis satisfies

$$
54\langle\widehat z|Q_{u,v}^{\Gamma}|\widehat z\rangle
=\sum_{x\in\mathbb F_3^3} z_x z_{u-x}
 \big(3\,\mathbf1_{v\cdot(2x-u)=0}-1\big).
$$

Indeed the untransposed Bell amplitudes are $\omega^{v\cdot w}/\sqrt{27}$ on $|w+u,w\rangle$. In the displayed contraction the two labels are paired by $x\leftrightarrow u-x$, so twice the real part of the phase is $2$ or $-1$.

For each charge representative the checker supplies positive weights $\lambda_\ell$ and rays $z_\ell$. It verifies, for every orbit $O$ on residual Weyl labels, the exact inequality

$$
\sum_{(u,v)\in O}
\left[h(u,v)-m-\sum_\ell\lambda_\ell
  \langle\widehat z_\ell|Q_{u,v}^{\Gamma}|\widehat z_\ell\rangle\right]\ge0 .
$$

There are 7 orbits for the neutral charge, 18 for the charged representative. Multiplying each inequality by the Bell probability per label on the orbit and summing yields expectation at least $m$: the remaining ray expectations in the partial transpose of the state are nonnegative. The neutral certificate has $m=-5/16$ and three rays. The charged one has $m=-3/8$ and five rays. No optimizer is required to replay either bound.

## Realizing both optima

For the neutral charge use $D=I\otimes|e\rangle\langle e|$ with $e=\varepsilon/\sqrt6$ the normalized three-qutrit determinant singlet. Its range is a three-dimensional invariant subrepresentation, and in collective coordinates $D=I\otimes xx^*$ for a unit $x$. Equivalently $D$ commutes with the collective Weyls and has rank three. The rank-one factor's three one-site and three two-site partial trace squared norms all equal $1/3$; the full trace has squared modulus one. Its three-site endpoint expectation is $1-1/2+1/4-1/8=5/8$. Since the normalized identity on the first site has expectation $-1/2$, the residual minimum is attained at $-5/16$.

For a nontrivial charge use $D=I\otimes|G_0\rangle\langle G_1|$ with $G_s=3^{-1/2}\sum_{j=0}^2\omega^{sj}|jjj\rangle$. Both vectors are collective Weyl eigenvectors on their three sites and their shift characters differ. Hence $D$ lies in a nonneutral global conjugation character. It has rank three, so its residual factor has rank one. The three one-site partial traces and the three two-site partial traces of $|G_0\rangle\langle G_1|$ all have squared norm $1/3$, and its trace is zero. Its endpoint expectation is $1-1/2+1/4=3/4$, giving $-3/8$ after the first identity factor. For both examples the kernel dual maximizer is $Y=BD$. For the charged example its singular values are $11/8$ three times, $1/8$ six times, $1/24$ fifty-four times and zero eighteen times. On the three equal-letter words the residual block is $[(3/2)|G_0\rangle\langle G_0|-I/8]\operatorname{diag}(\omega^{-j})$. On each word with exactly two different letters it is diagonal of modulus $1/24$, and on the all-distinct words it vanishes. The corresponding top-two truncation with a two-level projector on the first physical site has energy zero. [Direct physical replay over the Eisenstein integers](../../checks/four-copy-werner/dual-rank/charged_example.py)

## One-sided extension

Let $L$ be a three-dimensional collective Weyl subrepresentation contained in the leading left singular space of $Y$. In the collective coordinates it has the form $\mathbb C^3\otimes x$ for a fixed residual unit vector $x$. In the left polar decomposition $Y=(YY^*)^{1/2}V$, put $D=P_LV$. Then $DD^*=P_L$, $\|D\|_F^2=3$, $\langle D,Y\rangle=3s_1$, and $s_1=s_2$.

Decompose $D=\sum_\chi D_\chi$ into its nine collective conjugation characters. Every $D_\chi$ still has range in $L$, because that range constraint is invariant under collective conjugation. Hence each $D_\chi$ has the form $W_\chi\otimes xy_\chi^*$ and is a rank-one residual test. The character subspaces are orthogonal and $B$ preserves them. Writing $e_0=\|D_0\|_F^2/3$, the residual bounds imply

$$
\langle D,BD\rangle\le \tfrac{11}{8}\|D\|_F^2
 -\tfrac1{16}\|D_0\|_F^2,\qquad
R(Y)\le\tfrac29\langle D,BD\rangle\le\tfrac{11}{12}-\tfrac{e_0}{24}.
$$

The middle inequality is weighted Cauchy–Schwarz, valid for every $Y\in\operatorname{ran}B$. Taking adjoints gives the right-sided variant because the local identity projectors commute with adjoint. If $YY^*$ commutes with the collective Weyls its top eigenspace is invariant and contains such an $L$. The charged example realizes equality.

## Necessary symmetry breaking for every violating matrix

For an arbitrary nonzero $Y\in K_4$, set $D_Y=\langle Y,B^+Y\rangle$. Fix any three-dimensional collective Weyl subrepresentation $L=\mathbb C^3\otimes x$. If a matrix $E$ has range in $L$, each character component $E_\chi$ still has range in $L$. Its residual factor is rank at most one, giving $\langle E,BE\rangle\le(11/8)\|E\|_F^2$. Weighted Cauchy–Schwarz and the variational formula for the Frobenius norm restricted to this range yield

$$
 \|P_LY\|_F^2\le(11/8)D_Y .
$$

Normalize $\|Y\|_F=1$. Let $\rho=YY^*$ and let $\bar\rho$ be its twirl under the nine collective Weyl conjugations. The latter acts as identity on the collective qutrit tensored with a residual operator. Choose $L$ in its largest eigenspace. Since $P_L$ is invariant,

$$
3\lambda_{\max}(\bar\rho)=\operatorname{Tr}(P_L\rho)
 =\|P_LY\|_F^2\le(11/8)D_Y.
$$

Now suppose $R(Y)=1+v$ with $v\ge0$. Let $P$ project onto the top two left singular vectors of $Y$. The Hermitian difference $\rho-\bar\rho$ has trace zero, so its trace norm is at least $2\operatorname{Tr}(P(\rho-\bar\rho))$. Hence

$$
 \|\rho-\bar\rho\|_1
 \ge 2\left(v+\tfrac1{12}\right) D_Y
 \ge \tfrac19+\tfrac43v ,
$$

using $D_Y\ge2/3$ under the normalization. Taking adjoints gives the same bound for $Y^*Y$ and its twirl. The estimate holds after independently changing the physical basis on each of the four sites: conjugating $Y$ by a product unitary preserves $B$, the score, and the trace norm, and changes the Weyl frame in the stated fashion. Thus every violating matrix must break collective Weyl symmetry by a uniform trace-norm amount on both sides in every such frame. Genuine interference among different charge components still permits a candidate outside this bound's excluded region.

## Replay

From the repository root run `python3 checks/four-copy-werner/dual-rank/fixed_charge.py`. It uses the Python standard library and checks each of the $729$ labels once per representative. The distinct SU(3)-invariant calculation and its explicit singlet construction are detailed in [the singlet note](singlet-dual.md).
