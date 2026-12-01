# Null directions of the Werner form at exceptional qubit planes

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Take $n$ qutrits on each side. Write $H=I-|\Omega_3\rangle\langle\Omega_3|/2$ with $\Omega_3=\sum_{j=0}^2|jj\rangle$, $M=H^{\otimes n}$, and $q(C)=\langle\mathrm{vec}\,C,M\,\mathrm{vec}\,C\rangle$. A rank-two matrix is $C=AB^*$ for two-column factors. The column vector for a rank-one operator $xy^*$ is $x\otimes\bar y$. Fix $Q=\operatorname{span}(|0\rangle,|1\rangle)$ at each site and $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$. Write $J_S=\bigotimes_{i\in S}J$ and $\Theta_S v=J_S\bar v$.

The [plane-neighborhood theorem and geometric argument](qubit-plane-neighborhoods.md) use the following algebra. The results below characterize every zero with $\operatorname{ran}C\subset Q^{\otimes n}$, allowing arbitrary co-range. At each such zero they identify a physical site $i$ where the only null directions of the factor Hessian leaving the local qubit are simultaneous unitary rotations of the two factors. This strengthens the wedge second-variation argument of Mishra and Senthilkumar. Their Proposition 15 proves nonnegative second variation at spin-flip wedges. Their Theorem 16 and Tomar's Theorem 5.1 give positive neighborhoods of generic local-qubit planes. Tomar's Theorem 5.2 treats product planes under the endpoint condition on one fewer copy. [Mishra–Senthilkumar, section 6](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#6-local-structure-at-zero-planes) · [Tomar, Theorems 5.1 and 5.2](https://hexagonmath.org/2611.00466v1)

## All zero partners of a fixed qubit plane

Mishra and Senthilkumar already record the complete arbitrary-co-range kernel at a fixed qubit-supported plane. They credit an independent audit for the polynomial factorization and show that the kernel dimension is $3^{|E|}$. We give the calculation in our coordinates to identify the active sites needed for the transverse Hessian estimate. [Mishra–Senthilkumar, section 8, “The known zeros”](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#8-zeros-decide-the-sign-added-8-november-2026)

Let $A=[a,b]$ be a basis for the fixed plane. Identify its columns with multilinear forms $a(z),b(z)$ in homogeneous spinor variables $z_i=(z_{i0},z_{i1})$, by contracting site $i$ with $z_i^T$. Every form has degree one at each site. In the polynomial ring over $\mathbb C$ take $g=\gcd(a,b)$, $a=g r$, $b=g s$, with $r,s$ coprime. All these factors are multihomogeneous: in a graded polynomial domain the minimum and maximum degrees in each grading add under multiplication, so each factor of a homogeneous polynomial has a single degree there. Thus the sites separate into the spectator set $E$ on which $g$ has degree one, and the active set $D$ on which $r,s$ have degree one. The latter is nonempty because $a,b$ are independent. The ratio $r/s$ genuinely depends on every site in $D$. Otherwise regarding $r,s$ as coprime polynomials over the field of rational functions of the remaining sites would make both independent of that site (Gauss's lemma). Equivalently, for $S\subseteq[n]$ meeting $D$, generic contractions on $S^c$ leave two independent columns on $S$. Indeed, if all $2\times2$ minors of the resulting coefficient matrix vanished identically, its polynomial columns in the $S$ variables would be proportional over the field of the remaining variables.

On $Q_A\otimes\mathbb C^3_B$ the compressed one-site operator is the direct sum of $H_{QQ}=I_4-|\Omega_2\rangle\langle\Omega_2|/2$ and $I_Q\otimes|2\rangle\langle2|$. In particular it is positive. The first summand has the separable resolution
$$
 H_{QQ}=3\int |u\otimes Ju\rangle\langle u\otimes Ju|\,d\mu(u)
$$
for Haar probability on unit qubit spinors. One proof uses $\int |u u\rangle\langle u u|\,d\mu=(I+F)/6$ and conjugates the second qubit by $J$. Its antisymmetric unit vector becomes the maximally entangled unit vector up to phase.

Split $B$ by the mask $S$ on which its physical indices are the outside letter $2$. The direct-sum and integral decompositions show that $q(AB^*)=0$ precisely when every resulting product contraction vanishes. On $S$ one may test Alice against every computational basis word $\alpha$; on $T=S^c$ set $z_i=\bar u_i$. Denote the corresponding coefficients of Alice's vectors by $a_\alpha(z_T),b_\alpha(z_T)$. Bob's two contracted amplitudes in the vectorized matrix are polynomials $d_1(z_T),d_2(z_T)$: explicitly, on $T$ the bra acting on $\bar B$ is $(J u_T)^*$ with $J$ applied sitewise. For every $\alpha$ one obtains the polynomial identity
$$
 a_\alpha(z_T)d_1(z_T)+b_\alpha(z_T)d_2(z_T)=0 .
$$
The integrands are continuous nonnegative squares; zero integral gives zero everywhere, and homogeneity removes unit-length restrictions.

If $S$ meets $D$, generic column independence forces $d_1=d_2=0$. Otherwise choose a nonzero coefficient $g_\alpha$ of $g$ in the masked variables. Canceling it gives $r d_1+s d_2=0$. Coprimality yields $(d_1,d_2)=h_S(s,-r)$. Degree one on each site forces $h_S$ to live entirely on $E\setminus S$. Undoing Bob's spinor contraction amounts to complex conjugation and a sitewise $J$, with an immaterial scalar sign. Reassembling the mutually orthogonal masks puts all these $h_S$ into a single arbitrary qutrit spectator vector $h$. Thus, after reordering sites and absorbing scalar signs,
$$
 A=[r,s]\otimes g,\qquad B=[\Theta_D s,-\Theta_D r]\otimes h .
$$
Here the tensor notation attaches the same spectator ket to each column. Conversely every such $B$ gives zero, by the syzygy on $D$. A nonzero partner has rank two. The two logical columns on $D$ are a spin-flip wedge, and the spectators contribute one arbitrary rank-one matrix $gh^*$. In particular the description includes different spectator vectors on the two sides. More generally the same partner description holds if the fixed spectator $g$ is any qutrit vector, including one with local support of dimension three. Indeed, at fixed Alice frame $[r,s]\otimes g$ the compression factors into the logical compression and the positive definite spectator Bob operator $\langle g|M_E|g\rangle$. Positivity follows by partial transpose on product tests, since $M_E^{\Gamma_B}\succ0$. Its kernel imposes no spectator constraints and tensors the primitive logical kernel with all spectator Bob vectors. The primitive logical kernel just computed is one-dimensional.

## The masked Hessian with arbitrary spectators

Work at the displayed factored zero, and write $K=M_E^{\Gamma_B}=(I-F/2)^{\otimes |E|}>0$ on a pair of spectator spaces. Scale $g,h$ freely, keeping them nonzero. Split first variations $(X,Y)$ of the factors by the subset $S\subset D$ of active sites taking the outside letter $2$. The simultaneous local phase $\operatorname{diag}(1,1,e^{i\theta_j})$ on $A$ and $B$ preserves $q(AB^*)$, fixes the base factors on active sites, and gives the variation on $S$ the character $e^{i\sum_{j\in S}\theta_j}$. Consequently different masks are orthogonal for the real Hessian. For $S\ne\varnothing$ we compute the coefficient of $t^2$ in $q((A+tX)(B+tY)^*)$.

Condition on the qubit spinors on $D\setminus S$ using the separable resolution. For each tuple let $U$ be the resulting $2^{|S|}\times2$ logical Alice matrix with the spectator $g$ removed. Bob's matrix after removing $h$ is $V=J_S\bar U J$, since $(J u)^TJ=u^T$ on each contracted site. Entries of $U$ are holomorphic polynomials in $z=\bar u$ and those of $V$ are antiholomorphic. For the variations, $x_1,x_2$ and $y_1,y_2$ are the remaining spectator vectors after the same contractions, with their common outside word on $S$ suppressed. The $x_j$ are holomorphic in $z$, the $y_j$ antiholomorphic. On unit spinor charts the harmless common normalization factors cancel in ratios.

Define Hilbert-column matrices $L=[x_1\otimes h,x_2\otimes h]$ and $N=[g\otimes y_1,g\otimes y_2]$. Give their columns inner product weighted by $K$ and sum it over columns. Set $m=|S|$ and $\delta=\operatorname{Tr}(UV^*)$. The conditional quadratic coefficient is exactly
$$
 \|LV^*\|_K^2+\|NU^*\|_K^2+2(-1/2)^m\operatorname{Re}\big[\delta\langle L,N\rangle_K\big]. \tag{1}
$$
In fact the two tangent rectangles have the all-$2$ word on opposite sides on $S$. Every active site in each rectangle is off diagonal, so its local map acts as identity, and the two rectangles are orthogonal. The base residual in the all-$2$ diagonal corner is $(-1/2)^m\delta\,M_E(gh^*)$. The conversion of all spectator terms uses the matrix-element identity
$$
 \langle xy^*,M_E(gh^*)\rangle=\langle x\otimes h,K(g\otimes y)\rangle .
$$
It holds by transposing the Bob factor in computational coordinates. It imposes no separability or reality condition on $g,h$.

On a dense open set $U$ has rank two because $S\subset D$ is nonempty and $r,s$ are coprime. Put $G=U^*U$. Directly $V^*V=\operatorname{adj}G=(\det G)G^{-1}$. For even $m$ one has $\delta=0$, by symmetry of $J_S$. For odd $m$, $J_S$ is antisymmetric, and the magnitude of $\delta$ is twice the symplectic pairing of the columns of $U$. This is at most $2\sqrt{\det G}$: the spin flip of the first column is orthogonal to it, and Cauchy–Schwarz bounds its pairing against the component of the second column perpendicular to the first. Weighted Cauchy–Schwarz gives
$$
 \sqrt{\det G}\,|\langle L,N\rangle_K|\le\|LV^*\|_K\|NU^*\|_K
$$
by inserting $G^{1/2}$ and $(\operatorname{adj}G)^{1/2}$ on the Hilbert-column indices. Thus for $m\ge2$, (1) is bounded below by $(1-2^{1-m})(\|LV^*\|_K^2+\|NU^*\|_K^2)$. The same nonnegative bound extends by continuity. Equality after integration forces $x_j=y_j=0$ on the dense open set. Their polynomial coefficients all vanish. Every such mask is positive definite.

If $S=\{i\}$, $U$ is square and $UV^*=\gamma I_2$ with $\gamma=-\det U$ for the stated $J$. Equation (1) becomes
$$
 |\gamma|^2\,\|L U^{-1}-N V^{-1}\|_K^2. \tag{2}
$$
Indeed $V^*=\gamma U^{-1}$, $U^*=\bar\gamma V^{-1}$ and $V^{-1}(U^{-1})^*=I/\bar\gamma$. Since $K$ is positive definite, vanishing in (2) says, column by column,
$$
 (X_z U^{-1})_j\otimes h=g\otimes (Y_z V^{-1})_j,
$$
where $X_z=[x_1,x_2]$ and $Y_z=[y_1,y_2]$. Both sides hence equal $k_j(z)g\otimes h$. The left side gives a rational holomorphic $k_j$, the right a rational antiholomorphic one. On an affine chart where the determinant is nonzero, each is constant on an open ball by the Cauchy–Riemann equations. Polynomial identity then gives the same constant everywhere that the inverses exist. When no spinors were contracted, the scalars are constant directly. Polarizing the original contractions shows that $X$ and $Y$ are precisely the same row $k=(k_1,k_2)$ applied to the two base matrices on site $i$. These variations are the simultaneous infinitesimal rotations into the outside qutrit letter, generated locally by the skew-Hermitian block matrix with lower-left row $k$ and upper-right column $-k^*$.

Consequently at any active site the Hessian on directions carrying its outside letter is strictly positive on the orthogonal complement of these local rotations. In finite dimensions this gives a positive transverse gap at the specified zero. No genericity of the primitive logical plane was used.

## Further consequence

Combining this Hessian analysis with the classification of two-copy zeros gives open neighborhoods of all four-copy planes with local qubit support at any two sites. [Proof of the two-site extension](two-qubit-sites.md)

## Other local dimensions and coordinate verification

The algebra holds for fixed finite local dimensions $d_i\ge2$. For an active outside mask, retain its full word, giving an index $\alpha_i\in\{2,\dots,d_i-1\}$ at every outside site. Independent local phases on each outside level distinguish different words, and the base residual is diagonal on those words. Every word has the same formula (1). For a singleton site there is one independent synchronized tilt row for each outside level, together giving the full tangent of local rotations $Q\to Q^\perp$. The Bob partner calculation likewise splits into individual outside words. The spectator metric remains positive definite in every dimension. Turning these Hessian statements into unrestricted neighborhoods uses positivity on one fewer copy, as detailed in the companion geometric argument. The size of a neighborhood can depend on the fixed dimensions and plane.

The independent NumPy checker builds the physical rank-two tangent and curvature directly on the qutrit matrix space. It compares the scaled quadratic coefficient with (1), verifies the singleton completed square, and checks the larger-mask lower bound on deterministic Gaussian-integer examples with unrelated complex spectator vectors. It uses Python arbitrary-precision integers throughout. From the repository root run `python checks/four-copy-werner/first-loss/check_wedge_hessian.py`. [Coordinate checker](../../checks/four-copy-werner/first-loss/check_wedge_hessian.py) · [Local plane theorem](qubit-plane-neighborhoods.md)
