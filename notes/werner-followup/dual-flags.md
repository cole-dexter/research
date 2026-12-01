# Local projections on the singular subspaces of a Werner dual test

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Write $K=\operatorname{ran}B$, $B=I-H^{\otimes4}$ and $k_2(Y)^2=s_1(Y)^2+s_2(Y)^2$, with the conventions of the [dual formulation](low-rank-kernel.md#consequences-for-the-unrestricted-four-copy-problem). If the positive matrix $YY^*$ commutes with a local rank-one orthogonal projection at each of two different sites, then every $Y\in K$ with this property obeys
$$
k_2(Y)^2\le \langle Y,B^+Y\rangle .
$$
The same assertion holds with $Y^*Y$ in place of $YY^*$. The rank of $Y$ is arbitrary. Commutation is needed only for its left or right singular spaces.

Indeed the two projections commute with each other, as they act on different sites. Choose two leading left singular vectors in a simultaneous eigenbasis of the two projections and $YY^*$. Pair each with its corresponding right singular vector. If both left vectors have the same projection eigenvalue at either site, their joint local support there has dimension at most two. The one-sided qubit compression on that site is separable, so the three-copy endpoint applies to the physical singular truncation. If the eigenvalues differ at both sites, the two branches are locally orthogonal at both sites and the grouping theorem applies. A rank-one truncation already has positive energy. Thus some maximizing truncation is safe even at ties. The weighted Cauchy–Schwarz inequality for $B$ gives the stated bound. The same argument applies to any matrix $Z$ as a way to find a safe maximizing truncation, whether or not $Z\in K$. [One-site compression](two-qubit-sites.md#contracting-the-qubit-sites) · [Grouping theorem and original same-laboratory result](distinguishing-sites.md)

In particular this excludes the entire family
$$
Y=\sum_{i=1}^4 c_i I_i\otimes\bigotimes_{j\ne i}|a_j\rangle\langle b_j|,
$$
with arbitrary complex coefficients and arbitrary local vectors. At each site choose a unit vector orthogonal to both $a_j$ and $b_j$. The projection onto this vector commutes with every summand and its adjoint. This includes the [rank-six example attaining equality](active-identity-rank.md). The same flag argument allows arbitrary matrix blocks that preserve the local projection sectors.

## A quantitative necessary condition

Let $\|Y\|_F=1$, $Y\in K$, and suppose its dual ratio equals $1+v>1$. Put $T=(YY^*)^{1/2}$. For every pair $P,Q$ of rank-one local projections at different sites,
$$
\|[T,P]\|_F^2+\|[T,Q]\|_F^2\ \ge\ \tfrac16(\sqrt{1+v}-1)^2.
$$
The same holds with $T=(Y^*Y)^{1/2}$.

Use a unitary extension of the polar factor to write $Y=TU$. For a projection $P$ let $\mathcal E_P(X)=PXP+(I-P)X(I-P)$. The two commuting maps $\mathcal E_P,\mathcal E_Q$ are orthogonal projections in Hilbert–Schmidt space. Put $Z=\mathcal E_P\mathcal E_Q(T)U$. Then $ZZ^*$ commutes with $P,Q$, and
$$
\|Y-Z\|_F^2\le\|T-\mathcal E_P(T)\|_F^2+\|T-\mathcal E_Q(T)\|_F^2
 =\|[T,P]\|_F^2+\|[T,Q]\|_F^2.
$$
Choose a unit safe maximizing truncation $C_Z$ with $|\langle C_Z,Z\rangle|=k_2(Z)$. Weighted Cauchy–Schwarz gives $|\langle C_Z,Y\rangle|\le\sqrt{\langle Y,B^+Y\rangle}$. Using the triangle inequality first for the inner product and then for $k_2$ gives
$$
k_2(Y)\le\sqrt{\langle Y,B^+Y\rangle}+2\|Y-Z\|_F.
$$
The smallest eigenvalue of $B^+$ on its range is $2/3$. Inserting the assumed ratio and squaring proves the bound. The argument also works if $Z=0$ by choosing any safe unit rank-one test.
