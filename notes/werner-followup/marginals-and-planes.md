# Two reductions for the four-qutrit endpoint

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $G=I-|\Omega_3\rangle\langle\Omega_3|/2$, with unnormalized $\Omega_3$. The physical claim asks whether $G^{\otimes4}$ is two-block-positive between the two parties. The statements below are independent conditional reductions.

## A sufficient test from four one-site marginals

For a two-plane $P\subset (\mathbb C^3)^{\otimes4}$ with orthonormal generators $e_0,e_1$, put $\psi=(e_0\otimes|0\rangle+e_1\otimes|1\rangle)/\sqrt2$ with ancillary qubit $Q$. Let $\rho_J$ denote its marginal on $JQ$, lifted by identity on the other sites. The partial-trace criterion of [Bharti, Gajjala & Haug, Thm. 3.3](https://arxiv.org/abs/2607.24479) says that the endpoint holds for all rank-two operators with range inside $P$ iff

$$H=I-\sum_{i}\rho_i+\tfrac12\sum_{|J|=2}\rho_J-\tfrac14\sum_{|J|=3}\rho_J+\tfrac18\rho_{1234}\succeq0.$$

For every positive $X$ on $\mathbb C^d\otimes K$, $X\preceq d I_d\otimes\operatorname{Tr}_{\mathbb C^d}X$. It suffices to verify the bound for $X=|v\rangle\langle v|$ and sum over a spectral decomposition. For pure $X$, apply Cauchy–Schwarz to $\sum_a\langle v_a,z_a\rangle$, and then bound $\sum_a |\langle v_a,z_a\rangle|^2$ by $\sum_{a,b}|\langle v_b,z_a\rangle|^2$.

In particular, for any three-site set $J$, summing over the three sites one may drop gives $\rho_J\preceq\sum_{i\in J}\rho_{J-\{i\}}$. Each pair is counted twice in the sum over triples. Therefore

$$H\succeq I-\sum_i\rho_i+\tfrac18\rho_{1234}.$$

Consequently the entire plane is safe with normalized matrix-form margin at least $1-\|\sum_i\rho_i\|_\infty$. The sum norm test covers any pure one-erasure code plane whose every codeword has four maximally mixed one-site marginals: polarization implies each $\rho_i=I_6/6$ on $iQ$, so $H\succeq I/3$. More generally the test covers open perturbations by continuity, including independent one-site subspaces with biased marginals. Here “margin” refers to $\langle\delta,H\delta\rangle/\|\delta\|^2$, as in the BGH equivalence. In full generality $I-\sum_i\rho_i$ need not be positive, even at a known true endpoint witness: choose $P$ spanned by $|0000\rangle,|1000\rangle$. On $\psi$, the sum of one-site marginals has eigenvalue $1+3/2$. The residual multi-site terms are essential outside the criterion. The case of exactly four sites with local dimension three makes the coefficient cancellation exact.

## A sharp all-rank bound for any one-uniform code, through six sites

There is a shorter proof of the margin that applies to any number $k$ of sites and any dimension of the input code $Q$. Write $B_i=|\Omega_3\rangle\langle\Omega_3|/3$ for the normalized local Bell projector. The commuting family $B_i$ has a joint spectral decomposition indexed by the number $j$ of Bell hits. On such a sector, $G^{\otimes k}$ has eigenvalue $(-1/2)^j$. The line $1-(3/2)j$ is equal to this value for $j=0,1$ and is below it for every $j\ge2$. Thus

$$G^{\otimes k}\succeq I-\tfrac32\sum_i B_i.$$

If every codeword in $Q$ has one-site marginals $I_3/3$, polarization gives $\operatorname{Tr}_{\bar i}|e_b\rangle\langle e_a|=\delta_{ab}I_3/3$ for any fixed orthonormal basis $e_a$ of $Q$. The block of the one-sided compression of $B_i$ between $e_a$ and $e_b$ is the transpose of this partial trace divided by three, tensored with identity on Bob’s other sites. Thus the compression is exactly $I/9$. It follows that the **full spectrum** of the one-sided $G^{\otimes k}$ compression lies above $1-k/6$. This gives margins $1/3$, $1/6$ and $0$ at four, five and six sites. For four sites and a nearby arbitrary plane $P$, put $\delta=\|(I-P_Q)P_P\|$. A unit vector supported on $P$ has trace distance at most $\delta$ from its normalized projection onto $Q$, after extending projections by Bob’s identity. Since $G^{\otimes4}$ has spectral range $[-1/2,1]$, its expectation changes by at most $3\delta/2$, giving margin $1/3-3\delta/2$. The same argument applies for other $k$.

Mishra and Senthilkumar's [Proposition 14(d)](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/compression-notes/NOTES.md#L878) already uses the scalar inequality on a specific family of distance-two stabilizer codes. Their coset formula attains $1-k/6$ for $k\le9$ whenever their code exists, and yields negative eigenvalues from seven copies on. The argument above proves the same uniform lower bound for arbitrary one-uniform code subspaces, including nonadditive ones. Sharpness for particular codes does not determine the spectrum of an individual code. For $k\ge7$, negativity of a compressed operator can involve Schmidt rank above two. The result supplies no negative distillation witness.

## The sharp number of product branches needed for density

A plane with ordered generators $e_0,e_1$ corresponds to a tensor $T=|0\rangle e_0+|1\rangle e_1$ of dimensions $(2,3,3,3,3)$. Its CP rank is exactly the least number of product vectors in the physical four-qutrit space whose linear span contains this plane. Each decomposable tensor belongs to the cone over $\mathbb P^1\times (\mathbb P^2)^4$, of affine dimension $10$. Hence sixteen summands have closure of dimension at most $160<162$, so a generic plane cannot be approximated by spans of sixteen product branches. In particular even using arbitrary product vectors and arbitrary local bases does not make the at-most-16-word balanced coordinate code families dense.

Seventeen summands do suffice for density. Parameterize each decomposable term in the usual affine chart by a scalar and the nine nonleading vector coordinates, with all leading coordinates set to 1. The accompanying [exact Jacobian checker](../../checks/four-copy-werner/segre17.py) computes its 162-by-170 Jacobian at a specified integer point and obtains rank 162 modulo 101. Thus it has rank 162 over $\mathbb C$. The polynomial map is dominant and its image, being constructible, contains a nonempty Zariski-open set. This set is Euclidean dense in the tensor space. The slicing rank two is open, and convergence to two independent generators implies convergence of their span in the Grassmannian. Any given $C=\sum_{j=0}^1 e_jf_j^*$ is therefore approximated by rank-at-most-two operators $C_n=\sum_j e_{j,n} f_j^*$ with range in a span of seventeen product branches. Continuity of the Werner quadratic form gives equivalence of the full four-copy problem with positivity on the seventeen-branch family. A negative vector, if one exists, can be chosen in this family. The geometric nondensity below 17 does not rule out a proof through a convex reduction of the twirled moments.

This secant calculation is an application of familiar tensor-rank methods, with no priority claim for the generic rank of this format. It leaves a difficult gap between the special product families already controlled and the general 17-branch tests. These reductions establish neither a negative witness nor unrestricted nonnegativity.

## Balanced planes beyond all two-check stabilizer sectors in local bases

Let $D=\{x\in\mathbb F_3^4: \sum_i x_i=0\}$ and $g=(1,1,-1,-1)$. Partition $D$ into nine cosets $L$ of $\langle g\rangle$. For independently chosen phases on the 27 basis words set

$$v_L=3^{-1/2}\sum_{x\in L}e^{i\theta_x}|x\rangle,\qquad Q_\theta=\operatorname{span}\{v_L\}.$$

This nine-dimensional code is one-uniform. Tracing out three sites kills every off-diagonal matrix unit on $D$, since $D$ has Hamming distance two. Each coset uses all three symbols once in each position. Hence every unit superposition has marginal $I/3$ at each site. The margin theorem applies to the code, every plane inside it, and their local-unitary images.

This family of planes has real dimension at least 70 after local unitary changes. At the phase-zero code $Q_0$, take a plane $P$ spanned by $v_{\langle g\rangle}$ and the sum of the other eight $v_L$. The tangent space of the Grassmannian identifies with maps from $P$ into $P^\perp$. The tangent to $\operatorname{Gr}(2,Q_0)$ has real dimension $2\cdot2\cdot(9-2)=28$, with values in $Q_0$. Each coset contributes two independent real phase-difference directions modulo the common phase, with values in the orthogonal complement of $v_L$ inside the three-dimensional coordinate subspace on that coset. No coset projection of $P$ vanishes. The nine cosets are disjoint, so these give 18 further directions whose images lie in $\mathbb C^D\ominus Q_0$. Finally the six off-diagonal infinitesimal unitary rotations at each site move into $(\mathbb C^D)^\perp$. To see their independence, apply them to $v_{\langle g\rangle}$: each complexified generator $E_{ab}^{(i)}$ with $a\ne b$ picks the unique one of the three basis words having symbol $b$ at site $i$, and sends it to its one-site neighbor with symbol $a$. All 24 neighbors are different since any two of the base words differ in four positions. The 24 matrix units therefore have independent actions even over $\mathbb C$, which implies real independence for the 24 compact off-diagonal unitary directions. The three tangent subspaces have disjoint ranges, giving the asserted dimension bound by the rank theorem.

There are finitely many four-qutrit two-check stabilizer codes. For each fixed nine-dimensional code, all planes contained in its local-unitary orbit depend on at most $4\dim_{\mathbb R}\mathrm{PU}(3)+\dim_{\mathbb R}\mathrm{Gr}(2,9)=32+28=60$ real parameters. Their finite union cannot contain the preceding family. Thus some of the balanced planes certified above lie outside every locally rotated two-check stabilizer sector. This argument distinguishes geometric families; the Werner expectation is invariant under a smaller data reduction and stronger reductions may overlap.

Run from the repository root with Python 3.

- [segre17.py](../../checks/four-copy-werner/segre17.py) · `python3 checks/four-copy-werner/segre17.py`
- [balanced_family.py](../../checks/four-copy-werner/balanced_family.py) · `python3 checks/four-copy-werner/balanced_family.py`
