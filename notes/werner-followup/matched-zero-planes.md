# The zeros of the common-plane test in the matched parity sector

Cole Dexter and GPT 6.2 Astra · Supporting note to the [weight-four parity theorem](weight-four.md)

Let H be the 27 ternary words of length four with coordinate sum zero. Write Q for sixteen times the four-copy Werner form on matrices indexed by H on both sides. A physical qubit support at site i means that the two-dimensional range uses at most two symbols at that site, after a choice of basis. All supports identified here use the computational basis.

**Theorem.** If C≠0, rank C≤2, and the range and adjoint range lie in the same two-dimensional plane, then Q(C)=0 implies that this plane has physical qubit supports at two or more sites. If the trace of C is nonzero, then C is a scalar multiple of the sum of two coordinate projectors whose words have distance three. There are exactly 108 such projective zeros. The diagonal filter theorem below also provides an explicit bound for every complex logical coefficient.

Consequently some uniform δ>0 guarantees Q(C)≥0 for every matched rank-two matrix whose range and adjoint-range orthogonal projectors are within δ in operator norm.

Mishra and Senthilkumar proved the four-qutrit endpoint for Hermitian rank-two matrices and obtained the common-plane corollary. Tomar proved it in every local dimension. The result here identifies which physical supports can occur at equality under the additional matched-parity restriction. [Mishra and Senthilkumar, Theorem 3 and corollary](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/four-replica-notes/FOUR_COPY_THEOREMS.md) · [Tomar, Theorem 8.1](https://hexagonmath.org/pdf/2611.00466v1#page=14)

## A sharp equality calculation for Hermitian inputs

Let D be Hermitian, supported in a plane, with real eigenvalues α,β (including zero). Choose an orthonormal eigenbasis of that plane and write $p$ for its unit exterior product. Use the lexicographic order on words and put
$$
t=\sum_{x<y:\, d(x,y)=3}|p_{xy}|^2,\qquad
M_j=\sum_{d(x,y)=j}|D_{xy}|^2,\qquad
F=\sum_T\left|\sum_{(x,y)\in T}D_{xy}\right|^2.
$$
Here $T$ runs over the ordered distance-two fibers. The exact identity is
$$
Q(D)=(\alpha+\beta)^2-4\alpha\beta t+6M_3+16M_4+4F.
$$

Indeed the central form is $|\operatorname{Tr}D|^2-4\sum_{x<y:\,d(x,y)=3}D_{xx}D_{yy}$. Each principal minor $D_{xx}D_{yy}-|D_{xy}|^2$ equals $\alpha\beta|p_{xy}|^2$. The forward and reverse entries contribute the same M₃ mass. The remaining terms follow from the exact mismatch-sector formula, as in [the common-plane estimate and principal-minor calculation](matched-near-support.md#an-explicit-mass-bound-on-a-common-two-dimensional-space). In particular, the displayed formula is strictly positive at rank one. If $D\ne0$ and $Q(D)=0$, then $M_3=M_4=F=0$. The facts $0\le t\le1$ and $\alpha\beta\ne0$ leave precisely two possibilities: $\alpha=\beta$ and $t=1$, or $\alpha=-\beta$ and $t=0$.

For α=β, write D=αP and represent P by the Gram matrix of its nonzero two-dimensional row vectors. At distances unequal to three their lines are equal because t=1. At distance three they are orthogonal because M₃=0. Thus exactly two lines occur, and across classes all distances are three. Within a class all distinct pairs must have distance two, since their inner products are nonzero and M₄=0. If two distinct words in one class give a nonzero ordered entry, F=0 requires another nonzero entry in the same oriented fiber. Its row differs from the first row by distance two, so it belongs to the same class; its column does also. But the first row and the second column have distance four (the two mismatch directions are disjoint). This contradiction leaves exactly one word in each class. Conversely, a scalar multiple of the sum of those two coordinate projectors has zero energy. The number of coordinate pairs is 27·8/2.

For α=−β, write D=U diag(α,−α) U*. At all distance-three pairs of occupied words, the nonzero rows of U span the same line, since t=0. At all distance-three and distance-four pairs, D_xy=0. Hermiticity gives the same set S of occupied rows and occupied columns. If D is diagonal, it occupies only two words, so all four sites use at most two symbols. Otherwise some ordered distance-two entry D_ab is nonzero. Since F=0, another entry D_cd in its fiber is nonzero. Translations in H and coordinate permutations normalize

    a=0000, b=1200, c=0012, d=1212

The two crossed entries D_ad and D_cb vanish at distance four, so the two-by-two pivot is invertible. For each x∈S at least one of D_xb,D_xd is nonzero, by linear independence of the two column factors. By row/column symmetry the same is true of D_xa,D_xc. Thus S contains the four pivots and is contained in the following twelve words, within distance ≤2 of at least one member of each of {a,c} and {b,d}:

    0000 0012 0201 0210 0222 1002 1011 1020 1200 1212 2100 2112

For each of the 256 possible supports the following finite necessary conditions suffice. Attach to each occupied word its row line l_x and its orthogonal line for the nondegenerate indefinite Hermitian form diag(1,−1). Orthogonal complementation is an involution, and an isotropic line can be its own orthogonal. A zero D_xy identifies l_x with the orthogonal of l_y. Impose this for all distances ≥3. At distance three also identify the two row lines. Close the identifications under orthogonal complementation and transitivity. If only one non-forced-zero entry remains in an oriented distance-two fiber, suppress that entry too, since F=0. Iterate until stable. Discard support if either prescribed entry ab or cd vanishes or a required occupied row vanishes identically. The only surviving supports after this necessary test are

    0000 0012 1200 1212
    0000 0012 0210 1002 1200 1212
    0000 0012 1200 1212 2100 2112

Their numbers of qubit-supported sites are respectively four, four and two. Every actual occupied support satisfies the test.

For complex C write its phase-adjusted Hermitian real and imaginary parts D and E. The matched form is invariant under the adjoint, which is antiunitary for the underlying Frobenius norm. Thus Q(D+iE)=Q(D)+Q(E). Both parts act in the common plane, so both contributions are nonnegative. At zero, every nonzero part has rank exactly two and its range is the entire common plane. If Tr C≠0 choose the phase to make Tr D nonzero. The preceding semidefinite classification makes the common plane a coordinate distance-three pair. On the two-word block the form is |C_aa−C_bb|²+8(|C_ab|²+|C_ba|²), leaving only scalar multiples of its projector as zeros.

For the compactness implication, take any sequence of normalized matched negative witnesses whose two projector distances tend to zero. Pass to a convergent subsequence of matrices and both rank-two projectors. The limit is a normalized common-plane matrix with Q≤0. A rank-one vector has strictly positive energy. Taking the Bob partial transpose in a product-vector expectation gives a product-vector expectation of $(2I-\mathrm{SWAP})^{\otimes4}$, whose least eigenvalue is one. Thus the limit is rank two and has Q=0. Its range therefore has two qubit-supported sites. The previously established [two-qubit-sites neighborhood theorem](two-qubit-sites.md) protects its range with arbitrary co-range, contradicting the assumed sequence. For an arbitrary complex logical coefficient, this also covers local diagonal filters near a scalar multiple of the identity. For a positive diagonal $D$ the two filtered planes are $DE$ and $D^{-1}E$ for a common starting plane $E$. After scalar normalization, both $D$ and $D^{-1}$ converge to the identity as the condition number tends to one. For general invertible diagonal $D=V|D|$, the range and adjoint range acquire the same additional diagonal unitary $V$, preserving their projector distance. The action on the compact Grassmannian is uniformly continuous. The new δ is qualitative. A positive lower bound on the unconditioned expectation is precluded by the explicit zeros.

## How far can the two planes be separated by a diagonal filter?

Mishra and Senthilkumar studied congruences and independent filters on the two sides of an unrestricted witness in their November 1 squeeze-orbit notes. The following calculation concerns diagonal similarities on the matched parity code and gives an explicit sufficient condition on each distance-three pair. [Mishra and Senthilkumar, two-sided filters](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/orbit-notes/NOTES.md#two-sided-filters)

Let $B=ULU^*$, where $U:\mathbb C^2\to\mathbb C^{H}$ is an isometry and the logical coefficient $L$ is an arbitrary complex two-by-two matrix. Let $C=DBD^{-1}$ for any invertible diagonal matrix $D$ in the word basis. For fixed rows $x,y$ write $r_{xy}=|D_x/D_y|$. Denote the zero-mismatch central form on the diagonal $g$ by $S(g)=g^*Sg$. Similarity leaves $g$ unchanged.

**Filter bound.** If every distance-three pair with a nonzero entry in either direction satisfies
$$
r_{xy}^2+r_{xy}^{-2}\le8,
$$
then $Q(C)\ge 16M_4(C)+4F(C)\ge0$. In particular this holds for every $L$ whenever the condition number of $D$ is at most $\sqrt{4+\sqrt{15}}$. No factorization assumption on $D$ is needed.

To prove it, write $L=zI+T$ with $\operatorname{Tr}T=0$, and let $t$ be the squared distance-three Plücker mass of $\operatorname{ran} U$ as above. The Hermitian formula applied separately to the real and imaginary Hermitian parts of $B$ gives the identity
$$
R:=S(g)+2M_3(B)
  =4(1-t)|z|^2+2t\|T\|_F^2 .
$$
For an unordered distance-three pair put $u=|B_{xy}|,\ w=|B_{yx}|$. Choose phases of the two evaluation spinors and an orthonormal logical basis in which their coordinates are $(a,0)$ and $(b,c)$, all real. Multiplying those spinors by phases leaves $u,w$ unchanged. If either spinor vanishes, $u=w=0$. Otherwise, in this basis the two entries differ by $ac(T_{12}-T_{21})$ and $|ac|=|p_{xy}|$. Therefore
$$
(u-w)^2\le2|p_{xy}|^2\|T\|_F^2,\qquad
\sum_{x<y:\,d(x,y)=3}(u-w)^2\le R .
$$
The contribution to $R+8M_3(C)-2M_3(B)$ charged to this pair is at least
$$
(8r_{xy}^2-1)u^2-2uw+(8r_{xy}^{-2}-1)w^2 .
$$
Both diagonal coefficients are positive in the stated interval, and the determinant is $64-8(r_{xy}^2+r_{xy}^{-2})\ge0$. Summation gives the bound.

**Sharpness when the distance-two terms are discarded.** Fix $r>\sqrt{4+\sqrt{15}}$. The displayed two-by-two form has a negative direction $(u,w)$ with both coordinates positive. Indeed, fixing $w=1$ and taking $u=1/(8r^2-1)$ gives its determinant divided by $8r^2-1$. Take the three words $x=0000$, $y=1110$, $z'=1200$. The sole distance-three pair is $x,y$, and the three words have no distance-four pair. Give $U$ respective rows
$$
(1,\varepsilon)/\sqrt2,\qquad (1,-\varepsilon)/\sqrt2,\qquad
(0,\sqrt{1-\varepsilon^2})
$$
with $0<\varepsilon<1$ and set all other rows to zero. These columns are orthonormal and $t=\varepsilon^2$. For
$$
L=\begin{pmatrix}a&-s\\s&-a\end{pmatrix},\qquad
a=(u+w)/(1+\varepsilon^2),\qquad s=(u-w)/(2\varepsilon),
$$
we have $B_{xy}=u$ and $B_{yx}=w$. The reserve is now exactly
$$
R=(u-w)^2+\frac{4\varepsilon^2(u+w)^2}{(1+\varepsilon^2)^2}.
$$
Scale the letter zero at the first physical site by $r$, leaving the other local factors one. This gives a product diagonal of condition number $r$, with $D_x/D_y=r$. Sending $\varepsilon$ to zero makes $Q(C)-4F(C)-16M_4(C)$ strictly negative for the chosen $u,w$. Thus a proof that extends the uniform threshold must retain the coherent distance-two contributions on some inputs. The full physical form stays nonnegative in this example by the [four-row theorem](four-rows.md).

**The full form beyond the explicit cutoff.** Write $\kappa_*=\sqrt{4+\sqrt{15}}$. Every zero with $\kappa(D)\le\kappa_*$ still has at least two qubit-supported sites. In particular there exists $\varepsilon_0>0$ such that $\kappa(D)\le\kappa_*+\varepsilon_0$ suffices for the full physical form, for arbitrary complex $L$ and arbitrary invertible diagonal $D$. The extra width obtained by compactness is qualitative.

First consider equality in the lower bound $R+8M_3(C)-2M_3(B)\ge0$. It forces equality in the charge to every distance-three pair, including
$$
4(1-t)|z|^2=0,\qquad
(u-w)^2=2|p_{xy}|^2\|T\|_F^2 .
$$
Suppose a distance-three pair has $u\ne w$. Then $T\ne0$ and $p_{xy}\ne0$. In the adapted basis equality in $|T_{12}-T_{21}|^2\le2\|T\|_F^2$ forces zero diagonal and $T_{12}=-T_{21}$. If $z=0$ the two entries on this pair would be negatives of each other, so $z\ne0$ and $t=1$.

Every independent pair of occupied evaluation lines is now at distance three, because their entire squared Plücker mass is concentrated there. For each such pair the equality above forces $u\ne w$. Its charged two-by-two form must be singular, so $|D_x/D_y|$ equals either $\kappa_*$ or its reciprocal. Because $\kappa(D)\le\kappa_*$, the two moduli are the global minimum and global maximum of $|D|$. Three distinct evaluation lines would give three pairwise independent representatives, every pair joining opposite extrema, an impossibility. There must be exactly two distinct lines since $U$ has rank two. The isometry identity $U^*U=I$ then forces the lines to be orthogonal: two positive multiples of their rank-one projectors sum to the identity. For an orthogonal pair the two entries, up to phases, are $|p_{xy}| T_{12}$ and $|p_{xy}| T_{21}$ in its orthonormal logical basis. Their modulus difference squared is at most $|p_{xy}|^2\|T\|_F^2$, contrary to the displayed equality. Thus every distance-three pair has $u=w$. Its charged form at equal amplitudes is $(8r_{xy}^2+8r_{xy}^{-2}-4)u^2$, so equality forces $M_3(B)=0$ and $R=0$.

Now suppose $Q(C)=0$. The full form also forces $M_4(C)=F(C)=0$. Similarity preserves the zero pattern, including $M_4(B)=0$. The rank-one case is strictly positive. For rank two the reserve identity at $R=0$ leaves $t=1$ with scalar $L$, or $t=0$ with traceless $L$.

To apply the support proof even when $D$ does not factor by site, take a generic Hermitian part $B_\theta=\operatorname{Re}(e^{i\theta} B)$, where $\operatorname{Re}$ denotes the Hermitian part. Its support is the union of the supports of $B$ and $B^*$: each nontrivial entry has at most finitely many exceptional phases. Its logical coefficient has rank two for generic $\theta$, since the coefficient at $e^{2i\theta}$ of its determinant is $\det(L)/4\ne0$. Every nonzero distance-two entry of $B_\theta$ has a companion in the same fiber. Indeed an occupied entry from $B$ has such a companion by $F(C)=0$ and the common zero pattern of $B,C$. An entry coming from $B^*$ has a companion by transposing the same reasoning. All distance-three and distance-four entries vanish. If $t=1$ then $B_\theta$ is a nonzero scalar projector. If $t=0$ then $B_\theta$ is traceless and its distance-three Plücker coordinates vanish. The two support arguments above use the distance-two terms only to force companions, so they apply in both cases. The plane of $B_\theta$ therefore uses at most two symbols at two sites. Its row support is exactly that of $U$, and applying $D$ to $U$ preserves it.

Finally, a sequence of negative normalized matrices with filter condition numbers tending down to $\kappa_*$ would, after rescaling each filter to unit minimum modulus, have a convergent subsequence of filters, isometries and logical coefficients. The latter are bounded since $\|L\|_F\le\kappa(D)\|C\|_F$. The preceding result gives a qubit-supported pair of sites at its rank-two limit, contradicting the unrestricted range-plane neighborhood theorem.

An additional test for arbitrary filter condition number follows from the [weighted Plücker estimate](matched-near-support.md#a-condition-on-a-single-row-plane). For every $x,y$ the principal minor $g_xg_y-C_{xy}C_{yx}$ is unchanged by the similarity and equals $\det(L)|p_{xy}|^2$. Consequently
$$
Q(C)\ge |\operatorname{Tr}L|^2-4|\det L|t+6M_3(C)+16M_4(C)+4F(C).
$$
Indeed $\operatorname{Re}(\bar g_x g_y)\le |C_{xy}C_{yx}|+|\det L|\,|p_{xy}|^2$ and $2|C_{xy}C_{yx}|\le|C_{xy}|^2+|C_{yx}|^2$. If a phase makes every $g_x$ real, apply that phase to $L$ first. Then $\operatorname{Re}(\bar g_x g_y)=\operatorname{Re}(g_x g_y)$, so $|\det L|$ in the bound may be replaced by $\operatorname{Re}(\det L)$. For example, with $U$ and $L$ real and both eigenvalues of $L$ real, the bound implies nonnegativity at every filter condition number, since $(\operatorname{Tr}L)^2-4\det L$ is the squared eigenvalue difference.

## Hermitian inputs under arbitrary positive product diagonal filters

For a positive product diagonal $D_x=\prod_j d_j(x_j)$, the ratio $D_x/D_y=c_f$ is constant on each ordered mismatch fiber $f$ and equals $c_f^{-1}$ on its reverse. The matched diagonal entries remain unchanged. All noncentral fibers have nonnegative quadratic energies $Q_f$, so $s\mapsto Q(D^sBD^{-s})$ is convex. If $B$ is Hermitian up to a phase, each reversed pair has the same energy and contributes $(c_f^2+c_f^{-2})Q_f(B)$ after filtering. Thus $Q(DBD^{-1})\ge Q(B)\ge0$ at every condition number. Equality forces $B$ to be a Hermitian zero up to phase. The filter preserves its occupied computational support, so its range retains two qubit-supported sites and has an unrestricted nonnegative neighborhood.

For a general logical coefficient, opposite fibers can have unequal energies. Already $B=E_{xy}$ for distinct words in a two-word plane has positive energy in just one orientation. A local diagonal similarity can strictly decrease that energy. Positivity for all complex logical coefficients and all positive product diagonal filters remains unresolved.

As a limit on a different argument, requiring rank≤2 separately on every merged-partial-transpose unordered-letter fiber cannot replace global rank≤2. The diagonal matrix with coefficients one at 0000,1110,2220 has Q=−3, but at most two such words can lie in any single alphabet rectangle given by four unordered pairs of letters. The corresponding restricted matrix always has rank at most two.

## Exact replay

Run `python3 -B checks/four-copy-werner/check_matched_zero_planes.py` from the repository root. The [standard-library checker](../../checks/four-copy-werner/check_matched_zero_planes.py) verifies the full orbit of ordered pivots, the surviving supports and their qubit counts, and the number of distance-three coordinate pairs. It also checks a rational distance-three filter at condition number three where the omitted distance-two cost is necessary. The universal inequalities and the compactness arguments are written proofs.
