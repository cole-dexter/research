# Product-core equality and a sharp local bound for four qutrit copies

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $q_t(C)=\langle C,R_t^{\otimes4} C\rangle_{\mathrm{HS}}$ on matrices on $(\mathbb C^3)^{\otimes4}$, where $R_t(X)=X-tI\operatorname{Tr}X$, and put $g(t)=(1-2t)(1-t)^3$. The weak-coupling interval begins at zero, inside the positive-partial-transpose region.

**Theorem.** There exists $\epsilon>0$ such that for every $0<t<\epsilon$, the minimum of $q_t(C)/\|C\|_2^2$ is $g(t)$. Its minimizers are precisely nonzero scalar multiples of $P\otimes p_1\otimes p_2\otimes p_3$ up to site permutation, with $P$ a rank-two orthogonal projection on one qutrit and each $p_i$ a one-dimensional orthogonal projection. For every fixed $0<t<1/2$, these same matrices are strict local minimizers modulo this family. The compactness argument gives a qualitative global interval. The explicit radii below apply to neighborhoods of product cores.

At $t=1/2$ the normal Hessian and a positive neighborhood at the aligned product zero for arbitrary copy count were already treated in the public November 26 R004 calculation. The parameter-dependent local bound and the subendpoint interval are separate questions. [R004](https://github.com/doubleMcyber/open-results/blob/17dea9b2506eb7b7e8a716549837a172c9332521/results/R004-werner-hessian-equality/RESULT.md) Xinchen Yang also gives a rational Hessian certificate and a nonnegative neighborhood at the four-qutrit aligned product zero and its local-unitary orbit. [Yang’s four-copy certificate](https://github.com/SEKIRO-RANCE/burnside-werner-research/blob/a6473c5c624cd4b71dfc27dd0f2c6aa8b9b273ae/werner-finite-copy/paper/local_positivity.tex#L9-L25)

## First-order equality

Write $F(C)=5\|C\|_2^2-\sum_i\|\operatorname{Tr}_i C\|_2^2$. Mishra and Senthilkumar prove $\sum_i\|\operatorname{Tr}_i C\|_2^2\le3\|C\|_2^2+\|C\|_1^2$ and exhibit the displayed product cores as sharp. Equality in their bound forces a particularly simple factorization. [Theorem 1 and the proof of the block lemma, Steps 2–3](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/first-order-bound/paper/main.tex)

Choose any site $i$ and any orthonormal basis at that site, writing $C_{ab}$ for the remaining-site blocks. Equality in the main bound forces equality in the block lemma, hence in its triangle inequality $\|W\|_2=\sum_a\|C_{aa}\|_2$ where $W=\operatorname{Tr}_i C$. The proof is a chain of nonnegative slacks and works in every such basis. Each diagonal compression $C_{vv}$ for a unit vector $v$ is therefore a nonnegative scalar multiple of $W$. If $W=0$ all diagonal compressions vanish, and polarization gives $C=0$. Otherwise polarization shows that every $C_{ab}$ is a complex multiple of $W$, so $C=A_i\otimes W$ with $A_i$ positive semidefinite and trace one. Applying the induction equality of the original proof to any nonzero diagonal block gives equality for $W$ on the remaining sites. In the one-site base case equality $|\operatorname{Tr}W|=\|W\|_1$ implies positivity up to phase by polar decomposition. Hence the original matrix is a tensor product of positive operators up to phase. For rank at most two, $F=0$ also forces $\|C\|_1^2=2\|C\|_2^2$, i.e. rank two with two equal singular values. Tensor rank multiplicativity now gives exactly the stated product cores. Conversely they attain equality by direct calculation. This equality classification is valid for any fixed number of sites with the corresponding first-order bound.

## Normal quadratic form

We use a rank-two chart and retain the factor-of-two convention explicitly: the displayed quadratic forms are coefficients of $h^2$ along a real path of chart coordinates $hY$. The ordinary real Hessian is twice that form. By local unitaries fix the core $C_0=P\otimes|000\rangle\langle000|$, with $P=\operatorname{diag}(1,1,0)$ and write $S=\operatorname{ran}C_0$. In the split $S\oplus S^\perp$ the chart and its tangent are

$$C=\begin{pmatrix}I+A&B\\D&D(I+A)^{-1}B\end{pmatrix},\qquad Y=\begin{pmatrix}A&B\\D&0\end{pmatrix}.$$

Set $L_t=R_t^{\otimes4}-g(t)I$ and $G_t(C)=\langle C,L_t C\rangle/t$, continued at zero as $G_0=F$. All these expressions are polynomial in $t$ after continuation. The residual $L_t C_0$ is diagonal, zero on $S$. Thus $C_0$ is a critical zero of $G_t$ on the rank-two manifold for every $t$. For $t>0$ the quadratic form before division by $t$ is

$$\langle Y,L_tY\rangle+2\operatorname{Re}\operatorname{Tr}[(L_t C_0)|_{S^\perp}DB].$$

Organize tangent blocks by the spectator word $e\in\{0,1,2\}^3$ of the outside row or column. At $e=000$ there are $A\in M_2$, $B_0\in M_{2,1}$ and $D_0\in M_{1,2}$. For $e\ne000$, let $k$ be its Hamming weight, and write $B_e=(X\ \xi)$, $D_e=(Y'\ ;\eta)$ with $X,Y'\in M_2$, $\xi\in M_{2,1}$, $\eta\in M_{1,2}$, stacked as dictated by shapes. Put $s=1-2t$, $b=(1-t)^{3-k}$. No two different spectator words couple: a one-site matrix unit off diagonal is fixed by $R_t$, and a diagonal unit is paired only with diagonal units. The corner curvature pairs reversed matrix entries with the same outside word. The residual at an outside word $(j,e)$ is $b(-t)^k s$ for $j<2$ and $-2tb(-t)^k$ for $j=2$.

The block $e=000$ contributes to $G_t$ the following coefficient:
$$(1-t)^3\big(2\|A\|_2^2-|\operatorname{Tr}A|^2+2\|B_0-D_0^*\|_2^2\big).$$

At $k>0$ the contribution to $tG_t$ is
$$
(b-g(t))(\|B_e\|_2^2+\|D_e\|_2^2)
 -tb(|\operatorname{Tr}X|^2+|\operatorname{Tr}Y'|^2)
 +2b(-t)^k\operatorname{Re}\{s\operatorname{Tr}(XY')-2t\eta\xi\}.
$$
Indeed the $k$ unequal spectator matrix units each contribute one and the other $3-k$ spectator diagonal contractions each contribute $1-t$. The active-site contraction yields exactly the two trace losses. The residual formula gives the last term, including its signs for the outside active label.

Decompose the $2\times2$ blocks orthogonally into their scalar and traceless parts. Each paired part then has eigenvalues equal to its diagonal coefficient plus or minus the modulus of its cross coefficient, using the Frobenius norm on both blocks. In particular the lower eigenvalues of $tG_t$ in respectively the scalar, traceless and outside-active pieces are

$$b s[1-(1-t)^k-t^k],\quad b[1-s((1-t)^k+t^k)],\quad b[1-s(1-t)^k-2t^{k+1}].$$

The scalar lower eigenvalue vanishes exactly at $k=1$ for $0<t<1/2$, with scalar $Y'=X^*$. At $e=000$ the zero directions have $A$ a complex scalar and $B_0=D_0^*$. These account for complex scaling, active-site plane motions and the three spectator-line motions: exactly 18 real dimensions on the scaled cone, or 17 on its unit sphere. They are the tangent space of the minimizer family. At $t=0$ the same kernel follows from the continuation. On its Frobenius-orthogonal complement the least eigenvalue of the quadratic coefficient in $G_t$ is exactly

$$2(1-t)^2(1-2t),\qquad 0\le t<1/2.$$

To check the constant, the positive scalar eigenvalue at $k=1$ and the smaller scalar eigenvalue at $k=2$ both attain it. For $k\ge2$, $1-(1-t)^k-t^k\ge 2t(1-t)$ and $b\ge1-t$. The traceless bound is at least $2tb$, and the outside-active bound at least $tb(3-4t)$ since $k\ge1$. The smallest nonzero $e=000$ eigenvalue is $2(1-t)^3$ after division by $t$. These bounds give the formula at $t>0$ and by continuity at zero. The normalization uses $C_0$ of norm $\sqrt2$. Homogeneity gives the same quadratic coefficient in ambient unit tangent lengths at a normalized core: scale all chart variables together.

## From the quadratic form to the global result

Restrict to the compact set of unit Frobenius norm matrices of rank at most two. The rank-two stratum is smooth around the product cores; the locus of normalized cores is a finite disjoint union of compact smooth local-unitary and phase orbits. In tubular coordinates $(z,w)$ along and normal to an orbit, $G_t(z,0)=0$ and its first derivatives vanish for every $t$. On compact parameter intervals in $[0,1/2)$ the normal quadratic bound is uniformly positive. Continuity of the chart Hessian and Taylor's integral formula give a common smaller tube where $G_t(z,w)>0$ for $w\ne0$. This proves the local assertion for all fixed interior $t$. For the global assertion use, for example, the tube valid for $0\le t\le1/4$. On its compact complement $F$ is strictly positive by the first-order equality classification. Uniform convergence $G_t\to F$ on the compact normalized rank-constrained set preserves this strict inequality for all sufficiently small $t$. The exact product-core value $g(t)$ finishes the proof.

## Certified local radii

Let $C$ have unit Frobenius norm and rank at most two. Let $\delta$ be its Frobenius distance to the normalized product-core family, including its phases. For a nearest normalized core $P_0/\sqrt2$, the real inner product is $c=1-\delta^2/2$; choose the phase giving this real scalar. The orthogonal projection onto the entire complex line through this core is $(c/\sqrt2)P_0$. This is a nearest point of the full scaled family by monotonicity in $c$, and its residual is real-orthogonal to all tangent vectors of that smooth family. Rescale the matrix by $\sqrt2/c$ and subtract the unnormalized core to obtain $E=Y+Z$, where $Y$ is the preceding tangent chart and $Z=D(I+A)^{-1}B$ lies in the bottom corner. For the small distances below the top corner is invertible, so the matrix necessarily has rank two. Then
$$
y:=\|Y\|_2\le\|E\|_2=\frac{\sqrt2\,\delta\sqrt{1-\delta^2/4}}{1-\delta^2/2},\qquad Y\perp T_{P_0}(\text{scaled core family}).
$$
The orthogonality follows because the bottom corner is perpendicular to every rank-two tangent vector. For $y<1$, the chart estimate is $\|Z\|_2\le y^2/[2(1-y)]$, using $2\|B\|_2\|D\|_2\le y^2$. Write $u=y/(1-y)$.

Let $m(t)$ be the least eigenvalue of $R_t^{\otimes4}$ as a Hilbert–Schmidt operator, equal to $(1-3t)^4$ for $0\le t\le1/3$ and $1-3t$ for $1/3\le t\le1/2$. Its largest eigenvalue is one. The residual regarded as a matrix on the physical qutrit words has spectral norm $r(t)=\|L_t P_0\|_{\mathrm{op}}=2t(1-t)^3$. Indeed this is attained at the outside active label and zero spectator word, and the explicit diagonal formula bounds every other word. To control the nonlinear-corner error in the second-order term, use the trace-norm bound
$$
2|\langle L_tP_0,Z-DB\rangle|
 \le 2r(t)\frac{\|A\|_2\|B\|_2\|D\|_2}{1-\|A\|_2}
 \le\frac{2r(t)y^2u}{3\sqrt3}.
$$
The other errors are $2|\langle Y,L_tZ\rangle|\le (1-m(t))y\|Z\|_2$ by centering the spectral interval and using $Y\perp Z$, and $\langle Z,L_tZ\rangle\ge -(g(t)-m(t))\|Z\|_2^2$. Thus the normalized (rescaled matrix) gap before division by $t$, divided by $y^2$, is at least
$$
2t(1-t)^2(1-2t)
-\left(\frac{1-m(t)}2+\frac7{18}r(t)\right)u
-\frac{g(t)-m(t)}4 u^2 ,
$$
where $2/(3\sqrt3)\le7/18$. The case $y=0$ is the core itself. A positive lower bound proves the sharp local inequality and excludes equality elsewhere inside the tube.

The entries below give one uniform normalized Frobenius radius valid for every $0<t\le T$.

| $T$ | $1/3$ | $17/50$ | $2/5$ | $9/20$ | $23/50$ | $47/100$ | $12/25$ | $49/100$ | $99/200$ |
|---|---|---|---|---|---|---|---|---|---|
| radius | $1/10$ | $19/200$ | $11/200$ | $1/40$ | $39/2000$ | $7/500$ | $9/1000$ | $9/2000$ | $11/5000$ |

The standard-library radius checker upper-bounds $u$ by squared rational comparison. On $[0,1/3]$ the displayed margin divided by $t$ is a polynomial of degree three. On $[1/3,T]$ the margin itself is of degree at most four. In each case all its Bernstein coefficients on the given interval are strictly positive, verified with rational arithmetic. The independent matrix verifier constructs tangent Gram entries from the physical tensor map and chart curvature before comparing the analytic expressions. It checks both real and imaginary 320-dimensional tangent blocks at five exact values of $t$, certifying each polynomial identity of degree at most four. The proofs also account for the absent real–imaginary blocks, since all coefficient matrices and the core projection are real.

[Radius checker](../../checks/four-copy-werner/core-chart/core_radius.py) · [Hessian checker](../../checks/four-copy-werner/core-chart/full_chart_check.py) · [Replay instructions](../../checks/four-copy-werner/core-chart/README.md)

A separate argument using the active-site unitary group gives a normalized radius $31/1000$ uniformly through $t=1/2$ and classifies equality in that neighborhood. [Uniform bound and equality cases](uniform-core-neighborhood.md)

Counting blocks in Mishra and Senthilkumar’s Proposition 17 gives the exact physical nullity at a one-site projector times a three-site dyad. The Dicke pair has 42 additional null directions. [Proposition 17](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L628-L639) · [Spectator dimension count and replay](spectator-nullity.md)
