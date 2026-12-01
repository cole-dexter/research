# Local positivity at the 351 coordinate-pair zeros in the matching parity sector

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

Let $D=\{a\in\mathbb F_3^4:\sum_i a_i=0\}$, and restrict both parties of the four-copy qutrit Werner endpoint to the 27 words in $D$. Write $C=(C_{ab})_{a,b\in D}$ for a coefficient matrix, so that the Schmidt rank of the corresponding vector is $\operatorname{rank}C$. Scale the compressed partial transpose by 16 and call it $K$. Its entries are

$$
K_{ab,cd}=\prod_{i=1}^4
\left(2\,\mathbf1_{a_i=c_i}\mathbf1_{b_i=d_i}
-\mathbf1_{a_i=b_i}\mathbf1_{c_i=d_i}\right).
$$

Use $q(C)=\langle C,KC\rangle$ with the Frobenius inner product and $S_{ab}=(-1)^{\operatorname{dist}(a,b)}$ with Hamming distance. For distinct $a,b$, put $C_0=E_{aa}-S_{ab}E_{bb}$. Then $q(C_0)=0$ because the restriction to matched vectors is $K_{aa,bb}=S_{ab}$.

**Local result.** Every such $C_0$ has a neighborhood in which $q(C)\ge0$ for all complex matrices of rank at most two. Near $C_0$, its rank-two zeros form a smooth complex submanifold. Its complex dimension, including scalar multiples, is 5, 1 or 9 according as $\operatorname{dist}(a,b)$ is 2, 3 or 4. This leaves the global sign in the matching sector open.

There are 162 unordered pairs at distance two, 108 at distance three and 81 at distance four. Translating both words by $-a$ in $D$ reduces to the pair $(0,b-a)$. Permuting coordinates and simultaneously negating all coordinates preserve $K$. At distance two every nonzero difference has one 1 and one 2. At distance three the nonzero coordinates are all equal. At distance four exactly two coordinates are 1 and two are 2. These symmetries are transitive in each of the three cases.

Mishra and Senthilkumar already proved positivity in unrestricted neighborhoods of the signed GHZ zeros, which include these distance-four centers up to relabeling. The calculation here gives the dimension of the local zero set after parity restriction. The distance-two and distance-three centers have a common coordinate, outside the full local-support hypothesis of Tomar’s Theorem 5.1. The planes in Theorem 5.2 vary at a single site. [Mishra and Senthilkumar, §6, Theorem 16(a)](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md) · [Tomar, Theorems 5.1 and 5.2](https://doi.org/10.5281/zenodo.23992370)

## The quadratic term on the rank-two stratum

Fix the pivot indices $0,b$. Put $\epsilon=-S_{0b}$ and $D_0=\operatorname{diag}(1,\epsilon)$. The pivot minor is invertible at $C_0$, hence throughout a neighborhood in the rank-at-most-two variety every matrix has rank exactly two. In pivot-first order it has the unique local coordinates

$$
C=\begin{pmatrix}
D_0+Z & R\\ L & L(D_0+Z)^{-1}R
\end{pmatrix}.
$$

Let $T$ be the 104-dimensional complex space of matrices supported on the two pivot rows or columns. Its entries are $M=(Z,R;L,0)$. The vector $KC_0$ is diagonal, is zero on the pivot, and has entry $g_k=S_{k0}+\epsilon S_{kb}$ at a nonpivot index $k$. The linear term of $q$ vanishes, and its quadratic term in these coordinates is

$$
\langle M,KM\rangle+
2\operatorname{Re}\sum_{k\notin\{0,b\}}g_k
\big(M_{k0}M_{0k}+\epsilon M_{kb}M_{bk}\big).
$$

For the real and imaginary parts of $M$ this is the sum of two real symmetric forms with matrices $K_T+B$ and $K_T-B$. Here $K_T$ is the restriction to $T$, and $B$ has entries $g_k$ coupling $(k,0)$ to $(0,k)$ and $\epsilon g_k$ coupling $(k,b)$ to $(b,k)$, in both orders. The exact checker constructs these matrices separately for each distance. Every connected block has order one or two. It tests positive diagonals and nonnegative determinants, constructs a basis for each singular block, and verifies that the real and imaginary nullspaces coincide. Their common real dimension is 5, 1 or 9; consequently the nullspace in the complex tangent space has the corresponding complex dimension. Each kernel contains the scalar direction $C_0$. The other generators have support in the two off-pivot strips $L,R$.

## Integrating the null directions

Let $M(z)$ range over arbitrary complex linear combinations of the non-scalar kernel generators. Set $L=L(z)$ and $R=R(z)$ to its strips. Define

$$
F(z)=\begin{bmatrix}I\\ LD_0^{-1}\end{bmatrix},\qquad
G(z)=\begin{bmatrix}D_0 & R\end{bmatrix},\qquad C(z)=F(z)G(z).
$$

The matrices $\gamma C(z)$, with $\gamma$ near one, form a smooth embedded complex submanifold. The pivot block recovers $\gamma$ and the two strips recover $M(z)$ after division by $\gamma$. Its tangent space at $C_0$ is the entire kernel just computed. The following identities hold identically in all the complex coordinates $z$:

$$
F(z)^* K(C(z))=0,\qquad K(C(z))G(z)^*=0.
$$

These are finite polynomial identities. The checker expands $K(FG)$ in the holomorphic monomials $1,z_i,z_i z_j$, retaining repeated indices. For each monomial, it multiplies by the coefficient of each independent antiholomorphic factor $1,\bar z_i$ in $F^*$ and $G^*$. It checks that every resulting integer matrix is zero. Thus the test covers arbitrary complex coefficients and both left and right factor variations. Any rank-two tangent variation along the stratum has the form $\delta F\,G+F\,\delta G$. The identities therefore imply stationarity on the full rank-two stratum at every point of the displayed submanifold. They also imply $q=0$ there, either by contracting with $C(z)$ or by scaling.

Choose local real coordinates $(u,v)$ on the rank-two stratum with $v=0$ parametrizing this submanifold. At $C_0$ the Hessian is positive definite in the transverse $v$-directions. Positive definiteness persists after shrinking the coordinate neighborhood, since the Hessian depends continuously on $(u,v)$. For fixed $u$, the constant and linear terms in $v$ vanish at $(u,0)$. Taylor’s formula along the segment from $(u,0)$ to $(u,v)$ now gives $q(u,v)\ge c\|v\|^2$ for some $c>0$ throughout a smaller neighborhood. In particular equality there occurs exactly on the displayed submanifold, and a sequence of negative rank-two witnesses cannot converge to any of the 351 coordinate-pair zeros.

## Replay

Run `python3 parity_zero_neighborhood.py` in the directory containing the [verification script](../../checks/four-copy-werner/parity_zero_neighborhood.py). It uses the Python standard library and integer arithmetic. It checks the orbit sizes, all real and imaginary quadratic blocks, the null directions, and both coefficientwise stationarity identities. The reduction to three representatives and the neighborhood conclusion are the arguments given above.

A second checker constructs the compressed action from the sixteen physical partial traces. It verifies all 351 pairs individually and the transverse quadratic coefficients independently. [Independent verifier](../../checks/four-copy-werner/parity_audit.py)
