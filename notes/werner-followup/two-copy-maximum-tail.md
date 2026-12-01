# A dimension-independent linear maximum-tail bound for two Werner copies

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $C$ act on $H_1\otimes H_2$, where both spaces are finite dimensional. Write
$$
q(C)=\|C\|_F^2-\tfrac12\sum_{i=1}^2\|\operatorname{Tr}_iC\|_F^2+\tfrac14|\operatorname{Tr}C|^2 .
$$
For a two-plane $V$, let $\tau_i(V)$ be the sum of all but the two largest eigenvalues of the $i$th reduction of its orthogonal projector. In particular $0\le\tau_i\le2$. There exists an absolute constant $c>0$ such that for every rank-two $C$,
$$
q(C)\ge c\,\|C\|_F^2\max_{i=1,2}\{\tau_i(\operatorname{ran} C),\tau_i(\operatorname{ran} C^*)\}.
$$
For nonzero rank-one $C$ one may substitute any two-planes extending the supports, reducing $c$ to at most $1/8$. Mishra and Senthilkumar prove the corresponding bound with the minimum of the two local tails, for the range and the co-range separately. They prove the maximum-tail estimate on a restricted class and report the candidate optimal constant $(3-\sqrt5)/4$ for unrestricted planes from numerical searches. Their near-product example shows that the two nonnegative terms retained in their minimum-tail proof can both have order $\tau_{\max}^2$. We use their minimum-tail and singular-value estimates in the dimension reduction below. The unrestricted optimal constant remains open. [Mishra–Senthilkumar, two-copy thickness Theorem 1](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/two-copy-thickness/paper/main.tex#L40) · [Their unrestricted numerical observation and proof obstruction](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/two-copy-thickness/paper/main.tex#L418-L429) · [First-order bound](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/first-order-bound/paper/main.tex)

For a normalized four-qutrit rank-two matrix, each of the three $2+2$ groupings gives a two-copy test on local spaces of dimension nine. Thus the averaged endpoint form $Q_{22}(C)$ bounds below $c$ times the average, over these cuts, of the largest of their four range and co-range marginal tails. [Four-copy partition comparison](sharp-curve.md)

## Fixed local dimension

It suffices initially to consider the compact normalized rank-at-most-two set with both local dimensions equal to eight. The two-copy endpoint is nonnegative. A zero has rank two, and its range lies in a product of two local qubits by Tomar's Theorem A. Apply the zero-partner classification from the qubit-plane note to this range. For local dimension higher than three, masks carry one chosen outside basis label at each outside site. The terms from distinct words in these outside labels are orthogonal in the local identity sectors and the diagonal corner pairs only equal labels. Equivalently, independent diagonal phase rotations of the outside labels separate these terms. The proofs for one outside label then apply separately to each label. [Tomar, Theorem A](https://www.mefyi.com/papers/werner-endpoint-inequality/) · [Zero-partner classification and masked Hessian](wedge-null-masks.md)

First suppose that the ratio of the two primitive covector polynomials depends on both sites. The zero-partner classification gives a spin-flip wedge in the same pair of local qubits on both sides. For every nonempty mask, the factor Hessian is positive away from the synchronized local unitary tilts of the two factors. In fact the mask with both sites outside is positive definite, and the kernel on an individual outside row of a singleton mask is exactly the common row tilt. These are the two-active-site cases of the generalized wedge Hessian proof.

The second possibility is $C_0=P\otimes gh^*$ up to a complex scalar and site permutation, where $P$ is a rank-two active-site orthogonal projector. First take $g,h$ linearly independent and choose their span as the spectator qubit. The active-site Hessian masks are covered by the generalized wedge calculation. For the singleton spectator mask, condition on the qubit spinor at the active site. The two base logical rows before adjoining $g,h$ have the forms $(r(z),s(z))$ and the skew spin-flip of $(r(z),s(z))$, with $r,s$ independent linear forms. Their contraction vanishes, so there is no corner term. The two remaining squared norms vanish only if the two independent logical variation rows are scalar multiples of their respective base logical rows at each $z$. The same two-variable linear-polynomial syzygy forces each multiplier to be constant as $z$ varies. For a chosen outside spectator label, the two constants may differ. Since $g,h$ are independent, a single complex-linear row on their span can send the pair to any prescribed pair of constants. These are precisely the synchronized unitary tilts at the spectator site.

In both cases take the factor pair $(A,B)$ close to a full-column-rank factorization of the zero. To obtain such factors smoothly for a nearby rank-two matrix, fix two linearly independent columns at the base, use the corresponding columns as the left factor, and recover the coefficient matrix using their Gram inverse. A fixed logical change of basis matches the chosen base factors. Minimize its Euclidean distance to the orbit of the base pair under simultaneous local conjugations, and rotate back. The exterior rows are then real-orthogonal to every infinitesimal local unitary tilt of the base pair. Differentiating also along the generators associated with the imaginary multiples of each off-diagonal row yields complex orthogonality. In particular the exterior vector $y$ of the rotated pair (all rows that leave at least one local qubit) belongs to the fixed normal complement where the Hessian is positive definite. Write $x$ for the wholly qubit-supported factor rows. Joint phase symmetry of the exterior labels gives $D_y q((x,0))=0$ everywhere on the fixed locus, and $q((x,0))\ge0$ by the two-copy theorem. The expression here is the pullback of $q$ to the factor chart. By continuity of its real Hessian, Taylor integration along the exterior segment gives $q((x,y))\ge c_0\|y\|_F^2$ on a neighborhood. The least singular values of both local factor matrices stay bounded below there. For a full-rank column matrix $A$, its orthonormalized columns are $A(A^*A)^{-1/2}$, so the marginal tail of its column plane is at most the squared exterior-row norm of $A$ divided by its least singular value squared. Applying this argument to $B$ bounds the co-range tails as well.

It remains to treat the case where $g$ and $h$ are proportional. By normalization, local unitaries and phase choose the unnormalized core $P\otimes|0\rangle\langle0|$. In the orthogonal split by its two-dimensional range, an unconstrained rank-two chart is
$$
\begin{pmatrix}I+A&B\\D&D(I+A)^{-1}B\end{pmatrix}.
$$
Write $R(X)=X-I\operatorname{Tr}(X)/2$ on either site. At the core the normal residual is $(R\otimes R)(P\otimes|0\rangle\langle0|)=-P^\perp\otimes(|0\rangle\langle0|-I/2)$. Lower order terms vanish. The quadratic coefficient at spectator index zero is
$$
\tfrac12(\|A\|_F^2-|\operatorname{Tr} A|^2/2)+\tfrac12\|B_0-D_0^*\|_F^2 .
$$
For each spectator index $e\ne0$ write the side matrices as $(S_e\ \xi_e)$ and $(T_e\ ;\eta_e)$ split by active inside and outside directions. Its coefficient is
$$
\|S_e-\tfrac12\operatorname{Tr}(S_e)I\|_F^2+
\|T_e-\tfrac12\operatorname{Tr}(T_e)I\|_F^2+
\|\xi_e\|_F^2+\|\eta_e\|_F^2+\operatorname{Re}\operatorname{Tr}(\eta_e\xi_e).
$$
Indeed the off-diagonal spectator units are fixed by $R$ and the common outside entry of the residual equals $1/2$ at every outside active label. Distinct spectator indices do not couple, and the last three terms are at least half the sum of the two squared norms. The kernel is exactly complex scaling, active-plane rotations, and independent scalar $S_e,T_e$ for every $e\ne0$. These are precisely the tangents of the smooth local family
$$
\mathcal E=\{P'\otimes xy^*: P'\text{ a rank-two orthogonal projector},\; x,y\ne0\}.
$$
Every member of $\mathcal E$ is a critical zero since $R(P')=-P'^\perp$ makes its residual orthogonal to the rank-two tangent. Tubular coordinates along $\mathcal E$, continuity of the positive normal Hessian, and Taylor's theorem give $q(C)\ge c_1\operatorname{dist}_F(C,\mathcal E)^2$ locally. Each plane of each member of $\mathcal E$ has zero local tails. For a nearby rank-two $C$ with least singular value bounded below, and a nearby $Z\in\mathcal E$, the leakage of its left singular vectors from $\operatorname{ran}Z$ is at most $\|C-Z\|_F/\sigma_2(C)$. The same holds on the right by adjoint. This bounds all tails by a constant times $\operatorname{dist}_F(C,\mathcal E)^2$.

Compactness of the zero set gives finitely many such neighborhoods and a common positive constant. On their complement the normalized energy has a strictly positive minimum, and all tails are bounded by two. This proves the assertion in $8\times8$, with some $c_8>0$.

## Common finite compression in arbitrary dimensions

Normalize $\|C\|_F=1$, write $C=U\Sigma V^*$ with $U,V$ two-column isometries, and put $q=q(C)$ and $K=48-8\sqrt2$. For the left plane choose the best rank-two local projection in the site given by the minimum-tail inequality. Projecting the two left singular vectors by that local projection loses total squared norm at most $Kq$. Each projected vector has local Schmidt rank at most two, so the other site's reduced support of the pair has dimension at most four. This gives a product support of dimension $2\times4$ or $4\times2$. Perform this construction also on the right, where the favorable site can differ, and take the sum of the two subspaces on each individual site. The resulting product projection $P$ has local dimensions at most eight, and
$$
\|(I-P)U\|_F^2,\;\|(I-P)V\|_F^2\le Kq .
$$
Let $X=PCP$ and $D=C-X$. Schatten Hölder gives
$$
\|D\|_1\le2\sqrt{Kq},\quad \|(I-P)C(I-P)\|_1\le Kq,\quad\|X\|_1\le\sqrt2 .
$$
For the polarized two-copy form $b_q$, $|b_q(Y,Z)|\le(9/4)\|Y\|_1\|Z\|_1$. The partial trace of a rank-one operator has Frobenius norm at most the product of its vector norms, so the same bound for an arbitrary input follows by its singular-value decomposition. The Hilbert–Schmidt and scalar-trace terms have the same nuclear-norm estimate with their indicated coefficients.

Moreover $b_q(X,PC(I-P))=b_q(X,(I-P)CP)=0$. Independently rotate the exterior of each of the two local factors of $P$ by a phase. After expanding $I-P$ into its three exterior flag sectors, such a matrix has nonzero relative character, whereas $X$ is invariant. Consequently
$$
q(X)\le [1+\tfrac94(4+2\sqrt2)K]q .
$$
All these estimates are independent of the ambient dimensions. Compressing to the range of $P$ leaves the two-copy form and all marginal tails of $X$ unchanged. The compressed local spaces may be padded to dimension eight.

For completeness, restrict to $q\le1/(256K)$. Then $\|C-X\|_F\le1/8$. The singular-value inequality $q\ge(\sigma_1(C)-\sigma_2(C))^2/4$ implies $\sigma_2(C)>1/3$, and hence $\sigma_2(X)>1/8$ and $\|X\|_F\ge7/8$. Put $W=\operatorname{ran}X$. For either site let $Q_i$ minimize the leakage of $W$ into its outside subspace at that site. Understood on the full tensor product, it gives
$$
\sqrt{\tau_i(\operatorname{ran} C)}
\le\|(I-Q_i)U\|_F
\le\|(I-P_W)U\|_F+\sqrt{\tau_i(W)}
\le\frac{\|C-X\|_F}{\sigma_2(C)}+\sqrt{\tau_i(W)}.
$$
Here $P_W$ is the orthogonal projection onto $W$. The inequality for its contribution follows by writing $P_W U$ in an orthonormal basis of $W$ with contraction coefficients. The $8\times8$ result bounds $\tau_i(W)\le q(X)/(c_8\|X\|_F^2)$. The same reasoning applies on the right. These inequalities bound every tail by a fixed multiple of $q$. For larger $q$, the a priori tail bound two suffices. This proves the absolute, dimension-independent result.

In particular normalized near-zero sequences cannot retain nonzero Hilbert–Schmidt mass in unbounded local dimensions outside fixed common finite-dimensional compressions. After simultaneous local unitaries and taking a subsequence, the matrices converge in Frobenius norm to a genuine two-copy zero.
