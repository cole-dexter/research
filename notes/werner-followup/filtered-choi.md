# The exact four-copy Werner minimum for the collective factor I + X − 2X²

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

Let $X$ be the cyclic qutrit shift. In the collective-qutrit and residual coordinates of the [Weyl decomposition](weyl-dual.md), consider every physical matrix

$$
 C=(I+X-2X^2)\otimes xy^*,\qquad x,y\in\mathbb C^{27},\quad \|x\|=\|y\|=1.
$$

**Theorem.** The minimum normalized expectation of the four-copy endpoint on this family is exactly zero. The collective factor has rank two because only its uniform eigenvector has eigenvalue zero. Thus every test above is a physical Schmidt-rank-two vector. Independent local changes of physical Weyl frame preserve the result. The [full logical-factor theorem](collective-product.md) extends the inequality to every rank-at-most-two collective matrix with a shared residual dyad. The unrestricted sign allows arbitrary rank-two matrices and remains open.

This family previously gave an exact negative value in a relaxation requiring both positive partial transpose (PPT) and the computable cross-norm or realignment criterion. A local projection onto one residual qutrit in each laboratory recovers an inequality that both laboratories' product states must satisfy. [Previous relaxation and countermodels](charge-pairs.md)

## A qutrit product inequality

Write $b_{u,v}=27^{-1/2}\sum_z\omega^{v\cdot z}|z+u,z\rangle$ for residual Bell vectors, with $u,v,z\in\mathbb F_3^3$. For a single qutrit pair put $b=3^{-1/2}\sum_j|j,j\rangle$ and $\Pi_k=\sum_j |j+k,j\rangle\langle j+k,j|$. Use the cyclic Choi witness

$$ W=2\Pi_0+\Pi_2-3bb^* . $$

For product input $s\otimes t$, put $a_i=|s_i|^2$. Its expectation is $\sum_i(2a_i+a_{i+2})|t_i|^2-|\sum_i s_i t_i|^2$. For positive $a_i$, weighted Cauchy–Schwarz gives nonnegativity from $\sum_i a_i/(2a_i+a_{i+2})\le1$. Clearing denominators gives a cyclic permutation or reversal of $a^2b+b^2c+c^2a\ge3abc$, which follows by AM–GM. Continuity in $s,t$ covers zero entries. This qutrit witness is classical. [Choi, *Positive semidefinite biquadratic forms*, 1975](https://doi.org/10.1016/0024-3795(75)90058-0)

Embed the qutrit by $V|j\rangle=|j,+,+\rangle$, where $|+\rangle=3^{-1/2}\sum_i|i\rangle$. Each surviving residual Bell vector projects to $1/3$ times the normalized first-pair Bell vector. All others vanish. The diagonal entries of $9(V\otimes V)W(V\otimes V)^*$ in the residual Bell basis are consequently

$$ c(u,v)=\mathbf1_{v_2=v_3=0}\big(2\mathbf1_{u_1=0}+\mathbf1_{u_1=2}-3\mathbf1_{u_1=v_1=0}\big). $$

The diagonal operator with these entries has nonnegative expectation on products. Indeed the projection is local and Bell dephasing is an average of correlated local Weyl conjugations.

## Rational certificate for all complex residual products

Set $r=(u_1,u_2,u_3,-\sum u_i)$ and $s=(v_1,v_2,v_3,0)-(\sum v_i)\mathbf1$. On residual label $(u,v)$ let $h_k=(-1/2)^{\#\{j:r_j+k=s_j=0\}}$. Each $h_k$ is the physical endpoint eigenvalue on the normalized collective factor $X^k$. Orthogonality of charges gives $H=(h_0+h_1+4h_2)/6$ for the normalized energy of the stated family.

For any real vector $z$ on $\mathbb F_3^3$, set $Z=\sum_jz_j|j,-j\rangle$. The residual Bell diagonal of $54(ZZ^*)^\Gamma$ has entries

$$ P_z(u,v)=\sum_j z_jz_{u-j}\big(3\mathbf1_{v\cdot(2j-u)=0}-1\big). $$

This follows by evaluating the partial transpose on the Bell amplitudes. Its diagonal operator has nonnegative expectation on separable states, again by Bell dephasing.

Permute the four physical coordinates and apply any common matrix $\left(\begin{smallmatrix}1&e\\0&d\end{smallmatrix}\right)$ to each physical label $(r_j,s_j)$, for $e\in\mathbb F_3$, $d=\pm1$. This fixes each of the three charge targets and preserves its eigenvalue. The residual space is the symplectic orthogonal complement of the collective plane, since $r\cdot s=u\cdot v$. Its induced label transformations act by residual Clifford unitaries for determinant one. Determinant minus one also uses complex conjugation of the entire residual pair. Both transformations preserve separable states and permute the Bell probabilities. We can therefore replace the Bell distribution of a separable state by its average on the resulting 18 orbits without changing $\langle H\rangle$.

For four explicit integer rays and positive rational weights $\lambda_z$, exact enumeration verifies on every orbit $O$ that

$$ \sum_{(u,v)\in O}\left(32 H(u,v)-24c(u,v)-\sum_z\lambda_z P_z(u,v)\right)\ge0. $$

Eleven of these 18 sums vanish. Multiply each inequality by the probability per label on its orbit and sum. The Choi expectation and the four partial-transpose expectations are nonnegative on the averaged separable state. This proves the claimed lower bound for every complex $x,y$.

Take $x=|+,+,1\rangle$, $y=|+,+,0\rangle$. Their Bell distribution is uniform over $u_3=1$, $v_1=v_2=0$. The expectations in the three charges are $3/4,3/4,-3/8$, respectively. Their weighted sum is zero. An independent calculation in the physical 81-by-81 matrix basis sums all sixteen partial-trace terms and gives the same zero.

## Verification

From the repository root run `python3 checks/four-copy-werner/dual-rank/filtered_choi.py`. The script uses only integers and rational numbers. It checks the four rays, every orbit inequality, the three single-charge values and the physical equality example. Lean verifies the scalar product inequality after the Cauchy–Schwarz reduction. The projection, symmetry and orbit-summation arguments are given above. [Rays and exact physical replay](../../checks/four-copy-werner/dual-rank/filtered_choi.py) · [Lean proof of the cyclic inequality](../../proofs/four-copy-werner/FilteredChoi.lean)
