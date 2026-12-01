# A four-copy lower bound from the spectrum of the qubit branch

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md) · [Local flag reduction](local-flag.md)

Split one qutrit into a distinguished line and its orthogonal qubit on both sides, using the same local basis. Consider a block diagonal rank-two matrix with one rank-one branch on each block. If the qubit branch is Hermitian up to phase, the four-copy endpoint is nonnegative for every rank-one choice on the line. We obtain a positive margin whenever the vector defining the Hermitian branch has two nonzero Schmidt coefficients across the qubit and its tail. The same margin holds under the weaker hypothesis that the qubit branch has positive semidefinite partial trace up to phase. For three qutrit tails, nonnegativity also holds for normal partial traces whose two nonzero eigenvalues differ in argument by at most $\pi/3$.

## The two branches

Write $M_j=(I-|\Omega\rangle\langle\Omega|/2)^{\otimes j}$ in matrix-vector coordinates with unnormalized $\Omega$. Set $q_j(Y)=\langle Y,M_jY\rangle$ and $K=M_3^{\Gamma_B}=\bigotimes_{i=1}^3 (I-F_i/2)$, where $F_i$ swaps the two physical copies of tail site $i$. The three-copy theorem gives $q_3\ge0$ on rank at most two. Also $K\succeq I/8$. [MacCormack and Bao, three-copy result](https://doi.org/10.5281/zenodo.23992387)

In the convention $uv^*$ for a rank-one coefficient matrix, write
$$
 C=(|0\rangle\langle0|\otimes X)\oplus W,\qquad
 W=uv^*,\quad u=|1\rangle u_1+|2\rangle u_2,\quad
 v=|1\rangle v_1+|2\rangle v_2.
$$
Here $X$ has rank at most one and the tail vectors have arbitrary norms. Put $U=[u_1,u_2]$, $V=[v_1,v_2]$, $Z=UV^*=\operatorname{Tr}_{\rm qubit}W$ and $z=u_1\otimes v_2-u_2\otimes v_1$. The exact endpoint identity is
$$
 q_4(C)=\tfrac12 q_3(X-Z)+\langle z,Kz\rangle. \tag{1}
$$
Indeed the distinguished-site trace subtraction contributes $-q_3(X+Z)/2$. The remaining terms are $q_3(X)+\sum_{ij}q_3(u_i v_j^*)$. Subtracting $q_3(X-Z)/2$ leaves $\sum_{ij}q_3(u_i v_j^*)-q_3(Z)$. Partial transposition gives $\langle u_i v_j^*, M_3(u_k v_l^*)\rangle=\langle u_i\otimes v_l,K(u_k\otimes v_j)\rangle$, which identifies this difference with $\langle z,Kz\rangle$.

Throughout, the bounds are homogeneous in the original unnormalized matrix. Multiplying $C$ by a common phase preserves $q_4$ and multiplies $X,Z$ by that phase. If $\operatorname{rank}Z\le1$, (1) is nonnegative directly.

## A rank-three estimate

For any Hermitian operator $M\preceq I$ whose quadratic form $q$ is nonnegative on matrices of rank at most two, let $Z=s_1E_1+s_2E_2$ be a singular-value decomposition in orthonormal rank-one matrix units. For arbitrary rank-one $X$ put $a_j=q(E_j)$ and $d=\langle E_1,ME_2\rangle$. Then
$$
 q(X-Z)\ge 2s_1s_2(\operatorname{Re}d-\sqrt{a_1a_2})\ge-2s_1s_2. \tag{2}
$$
On the span of $X$ and $E_j$ every matrix has rank at most two, so $|\langle X,ME_j\rangle|\le\sqrt{q(X)a_j}$. Completing the square in $\sqrt{q(X)}$ gives the first inequality. Cauchy–Schwarz for $I-M$ gives $|d|\le\sqrt{(1-a_1)(1-a_2)}$. Since $0\le a_j\le1$, ordinary two-dimensional Cauchy–Schwarz gives the second inequality. For three qutrits $M_3\preceq I$ by its spectrum. The coefficient two is attained for this actual operator: take $T=|0\rangle\langle1|\otimes|0\rangle\langle1|$, $Z=(|0\rangle\langle0|+|1\rangle\langle1|)\otimes T$ and $X=-2|2\rangle\langle2|\otimes T$. Then $s_1=s_2=1$ and $q_3(X-Z)=6-16/2=-2$.

A version in terms of the ordered singular values $\lambda_1,\lambda_2,\lambda_3$ of $Y=X-Z$ is
$$
 q(Y)\ge -2\lambda_2\lambda_3
       +\tfrac12(\lambda_2+\lambda_3-\lambda_1)_+^2. \tag{3}
$$
To see the origin of the bound, put $S=I-M\succeq0$. If $h=\langle Y,SY\rangle>0$, the vector $w=SY/\sqrt h$ obeys $ww^*\preceq S$ in matrix-vector coordinates. Its expectation against any rank-two unit test is at most one in squared modulus. Equivalently the two largest squared singular values of $w$ sum to at most one. Hence $\sqrt h=|\langle Y,w\rangle|$ is bounded by the standard $2$-support norm of the singular-value vector of $Y$. For three ordered entries, maximize $\lambda_1 r+(\lambda_2+\lambda_3)s$ subject to $r\ge s\ge0$, $r^2+s^2\le1$: the third dual entry can equal $s$. When $\lambda_1\ge\lambda_2+\lambda_3$ the squared maximum is $\lambda_1^2+(\lambda_2+\lambda_3)^2$; otherwise it is $(\sum_j\lambda_j)^2/2$. Subtracting from $\|Y\|_F^2$ gives (3), with $h=0$ immediate. [Argyriou, Foygel and Srebro, Proposition 2.1](https://arxiv.org/abs/1204.5043) · [Johnston and Kribs, Schmidt norms](https://doi.org/10.1063/1.3459068)

For arbitrary branches, (1) and (2) already prove $q_4(C)\ge\|z\|^2/8-s_1s_2$. The product of the two Schmidt coefficients of $z$ is $s_1s_2$: both equal $\sqrt{\det(U^*U)\det(V^*V)}$, by the two-dimensional exterior power applied to $UV^*$ and $UJV^{\mathsf T}$, $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Thus for rank-two $Z$ a Schmidt-coefficient ratio of $z$ at least $4+\sqrt{15}$ suffices, as does $\langle z,Kz\rangle\ge s_1s_2$. The following estimate instead uses the relative orientation of $Z$ and $z$.

## Positive partial trace up to phase

**Theorem.** If $Z$ is positive semidefinite up to phase and has nonzero singular values $s_1,s_2$, then $q_4(C)\ge s_1s_2/8$. In particular if $W=e^{i\phi}uu^*$ and $u$ has Schmidt coefficients $p_1,p_2$ across the qubit and its tail, then $s_j=p_j^2$ and the bound is $p_1^2p_2^2/8$. The normalization is $\|W\|_F=\|u\|^2=p_1^2+p_2^2$. No condition relates the two vectors defining $X$.

First remove the common phase and write $Z=E D E^*$, $E=[a,b]$ an isometry, $D=\operatorname{diag}(s_1,s_2)>0$. The tail columns satisfy $U=ED^{1/2}G$, $V=ED^{1/2}G^{-*}$ for an invertible two-by-two $G$, since $UV^*=Z$. Here $G^{-*}=(G^*)^{-1}$. The coefficient matrix of $z$ on $E\otimes E$ is
$$
 D^{1/2}GG^* J D^{1/2}/\overline{\det G}.
$$
Indeed $J(G^{-*})^{\mathsf T}=G^*J/\overline{\det G}$. Its skew-symmetric part is a scalar multiple of $J$ with modulus $\sqrt{s_1s_2}\operatorname{Tr}(GG^*)/(2|\det G|)\ge\sqrt{s_1s_2}$. Thus the antisymmetric part of $z$ has squared norm at least $2s_1s_2$ and is parallel to $\psi_-=(a\otimes b-b\otimes a)/\sqrt2$. For Hermitian $W$ the equality of these norms also follows by a Schmidt decomposition of $u$.

Set $\psi_+=(a\otimes b+b\otimes a)/\sqrt2$ and $k_\pm=\langle\psi_\pm,K\psi_\pm\rangle$. The positive operator $K$ commutes with global swap $F_1F_2F_3$, hence $\langle z,Kz\rangle\ge2s_1s_2k_-$. Write $P_a=aa^*$, $P_b=bb^*$. The same symmetry and partial transposition give $\langle P_a,M_3P_b\rangle=(k_+-k_-)/2$, which is real. By (1) and the first inequality of (2),
$$
 q_4(C)\ge s_1s_2\left((3k_-+k_+)/2-
                  \sqrt{q_3(P_a)q_3(P_b)}\right). \tag{4}
$$

Let $r_i^a=\operatorname{Tr}[(\rho_i^a)^2]$ be the one-site marginal purity of $a$, and $R_a=\sum_i r_i^a$, with the analogous definitions for $b$. Complementary reductions of a pure state have equal nonzero spectra. Expansion of the three trace subtractions therefore gives
$$
 q_3(P_a)=7/8-R_a/4,\qquad
 \sqrt{q_3(P_a)q_3(P_b)}\le 7/8-(R_a+R_b)/8.
$$
On a global antisymmetric vector, at least one local swap sign is negative, so $k_-\ge3/8$. On $\psi_+$ the number of negative signs is zero or two. The corresponding eigenvalues of $K$ are $1/8$ and $9/8$. Consequently
$$
 k_+=1/8+\tfrac14\sum_i(1-\langle\psi_+,F_i\psi_+\rangle)
       \ge 1/8+(3-R_a-R_b)/4.
$$
For the last inequality, each expectation is $\operatorname{Tr}(\rho_i^a\rho_i^b)+\operatorname{Tr}(\rho_{\bar i}^a\rho_{\bar i}^b)$. By Hilbert–Schmidt Cauchy–Schwarz and complementary purities this is at most $2\sqrt{r_i^a r_i^b}\le r_i^a+r_i^b$. Substitution in (4) leaves $1/8$. This proof of the positive-trace case uses no dimension estimate on the tail purities.

## Normal partial traces in a sector

Suppose $Z=E D\Theta E^*$, where $D=\operatorname{diag}(s_1,s_2)>0$ and $\Theta=\operatorname{diag}(e^{i\alpha},e^{i\beta})$. Set $c=\cos(\alpha-\beta)\ge0$. In the preceding factorization replace $V$ by $E\Theta^*D^{1/2}G^{-*}$. The coefficient matrix of $z$ thus acquires a right-hand factor $\bar\Theta$. With $H=GG^*$ the squared norm of the skew part becomes
$$
 \frac{s_1s_2}{2\det H}\left|H_{11}e^{-i\beta}+H_{22}e^{-i\alpha}\right|^2
 \ge s_1s_2(1+c).
$$
This follows from $H_{11}H_{22}\ge\det H$ and $(H_{11}-H_{22})^2\ge0$. The total squared norm of $z$ is at least $2s_1s_2$ by its two Schmidt coefficients. As its skew part lies on $\psi_-$, the bound $K\succeq I/8$ gives
$$
 \langle z,Kz\rangle\ge s_1s_2[1/4+(k_--1/8)(1+c)].
$$
For the singular units of $Z$ the real cross term in (2) is now $c(k_+-k_-)/2$. Substitution of the same bounds for $k_-,k_+$ and the geometric mean, using $c\ge0$, yields
$$
 q_4(C)\ge\frac{s_1s_2}{8}\big[(1-c)(R_a+R_b)-3+4c\big]
        \ge\frac{s_1s_2}{8}(2c-1)
$$
for three qutrit tails, since each one-site purity is at least $1/3$. This proves the sector assertion and gives a strictly positive margin for phase spread less than $\pi/3$ and rank-two partial trace.

All the stated endpoint-nonnegative classes have the four-qutrit interior margin $(1-2t)(1-t)^3\|C\|_F^2$ by the sharp-curve comparison. The unrestricted flag class includes nonnormal partial traces for which these estimates leave the sign unresolved. [Sharp four-copy comparison](sharp-curve.md) · [Local flag reduction](local-flag.md)
