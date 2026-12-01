# Optimizing the two branches of a four-qutrit flag

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md) · [Local flag problem](local-flag.md)

The freedom to factor the qubit branch of a four-copy flag can be eliminated exactly. The minimum of its positive correction term is the reciprocal of a positive generalized eigenvalue of two real $4\times4$ matrices. Starting from a specified rank-three obstruction on three copies, only a choice of a line and a complementary plane in $\mathbb C^3$ remains. Numerical searches using this reduction found no negative four-copy flag. The flag problem and the unrestricted four-copy endpoint remain open.

## The exact correction for a fixed partial trace

Write $M_3$ for the three-copy endpoint form on vectorized matrices, $q_3(D)=\langle D,M_3D\rangle$, and $K=M_3^{\Gamma_B}=\bigotimes_{i=1}^3(I-F_i/2)$, where $F_i$ exchanges the two local qutrits. We use row-first vectorization, so $\operatorname{vec}(xy^T)=x\otimes y$. In the flag, $X=u_0v_0^*$ is the line branch; the qubit branch has vectors $\sum_{i=1}^2|i\rangle u_i$ and $\sum_{i=1}^2|i\rangle v_i$. Its partial trace is $Z=UV^*$, where $U=[u_1,u_2]$ and $V=[v_1,v_2]$. For $z=u_1\otimes v_2-u_2\otimes v_1$, the exact flag identity is
$$
 q_4(C)=\tfrac12q_3(X-Z)+\langle z,Kz\rangle. \tag{1}
$$
This follows by expanding the partial trace on the flag site and transposing Bob on the two cross terms. As $K\succeq I/8$, any negative flag requires $q_3(X-Z)<0$. Three-copy positivity on matrices of rank at most two then forces $X-Z$ to have rank three and $Z$ to have rank two. [Derivation of the flag identity](flag-branch.md) · [Three-copy endpoint theorem](https://hexagonmath.org/2611.00464v1)

**Proposition.** For any rank-two $Z$, choose a full two-column factorization $Z=UV^*$. Put $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and use the Pauli matrices $\sigma_0=I,\sigma_1,\sigma_2,\sigma_3$. Define
$$
 b_\mu=\operatorname{vec}(U\sigma_\mu J V^T),\quad
 B_{\mu\nu}=\operatorname{Re}\langle b_\mu,Kb_\nu\rangle,\quad
 E=\operatorname{diag}(1,-1,-1,-1).
$$
Then $B$ is real symmetric positive definite. The minimum of $\langle z,Kz\rangle$ over all two-column factorizations of $Z$ is
$$
 \gamma(Z)=\frac1{\lambda_{\max}(B^{-1/2}E B^{-1/2})}. \tag{2}
$$
In particular this value is independent of the chosen initial factorization.

**Proof.** Every factorization is given by $U'=UG$, $V'=VG^{-*}$ with $G$ invertible. Its alternating tensor is $\operatorname{vec}(U G J\bar G^{-1}V^T)$. The two-dimensional determinant identity gives $GJ\bar G^{-1}=GG^*J/\overline{\det G}$. Up to a unit complex scalar the new tensor is therefore $\operatorname{vec}(U H J V^T)$ for $H=GG^*/|\det G|$. These $H$ are exactly the positive Hermitian matrices of determinant one, since $G=H^{1/2}$ realizes each.

Write $H=\sum_\mu h_\mu\sigma_\mu$ with real $h$. Its determinant is $h^TEh$, and positive definiteness at determinant one selects $h_0>0$. The cost is $h^TBh$. Because $U,V$ have full column rank, the map $H\mapsto UHJV^T$ is injective. Since $K\succ0$, this proves $B\succ0$. The largest eigenvalue of $B^{-1/2}EB^{-1/2}$ is its unique positive eigenvalue by Sylvester inertia. Its Rayleigh quotient bounds $h^TEh/h^TBh$ from above. A maximizing eigenvector provides a minimizing $h$ after rescaling to $h^TEh=1$ and choosing the sign giving $h_0>0$. This proves (2).

One practical consequence uses only the rank-two matrix $Z$. Put $\Gamma(X,Z)=\langle X,M_3 Z\rangle$. Completing the square in the complex scale of the line branch in (1) shows that four-copy positivity on the entire flag is equivalent to
$$
 \sup_{\operatorname{rank}X=1}\frac{|\Gamma(X,Z)|^2}{q_3(X)}
 \ \le\ q_3(Z)+2\gamma(Z)
 \qquad\text{for every rank-two }Z. \tag{3}
$$
Every denominator is positive by $K\succeq I/8$ on product tests. The rank-at-most-one cases of $Z$ already follow from (1). The independent branch estimate $q_3(X-Z)\ge-2s_1(Z)s_2(Z)$ also gives a sufficient certificate from (2). Whenever $\gamma(Z)\ge s_1(Z)s_2(Z)$, every flag with this partial trace is safe for every line branch. [Branch bound](flag-branch.md)

## Starting with a negative three-copy residual

Fix a rank-three matrix $R=A\Sigma B_0^*$ in singular value decomposition, where the three columns of $A$ and $B_0$ are orthonormal and $\Sigma$ is strictly positive diagonal. Then the possible line branches $X$ for which $Z=X-R$ has rank two are exactly
$$
 X=A\Sigma L B_0^*,\qquad L^2=L,\quad \operatorname{rank}L=1.
$$
Indeed $\operatorname{ran}R\subseteq\operatorname{ran}X+\operatorname{ran}Z$ and both sides have dimension three, and the same applies to the adjoints. In these three-column coordinates the condition is that $I-L$ have rank two. A rank-one $L=ab^*$ has this property precisely for $b^*a=1$. The projection can be oblique. Its image line and kernel plane have eight real parameters in total. For this specified residual the violation criterion is the existence of an $L$ with
$$
 2\gamma(A\Sigma(L-I)B_0^*)<-q_3(R).
$$
Formula (2) computes the correction exactly for each $L$. The outer search need only access the $9\times9$ physical compression $(A\otimes B_0)^*K(A\otimes B_0)$.

## Finite physical searches

Every reported final flag was reconstructed as the actual $81\times81$ matrix. An independent evaluator summed the squared Frobenius norms of all sixteen partial traces with weights $(-1/2)^{|S|}$. The reported four-copy scores are divided by $\|C\|_F^2$.

| Search | Run settings | Observed result |
| --- | --- | --- |
| Alternation on physical flag vectors | Seed 417024; 72 starts distributed equally across dense complex, perturbed core, sparse, ternary code-supported, perturbed GHZ and dense real initializations. Each half-sweep minimizes the normalized quadratic form by an $81\times81$ Hermitian eigensolve. | 1,398 conditional updates; minimum direct score $-3.47\times10^{-16}$ to outward rounding. Largest direct-versus-eigenvalue difference $1.60\times10^{-15}$. |
| Equivariant starts | Seed 407149; 512 independent pairs of isometric $1\oplus2$ frames for the diagonal $\mathrm{SU}(2)$ on three tails, drawn from singlet and doublet multiplicity spaces of dimensions four and five. Also 36 full flag alternations from these initializations. | Maximum scale- and phase-optimized ratio $(2/3)|\theta|^2/(g\beta)$ was 0.088335 to outward rounding. The second comparison state has ratio $169/160>1$. Minimum direct score after alternation was $-5.47\times10^{-16}$ to outward rounding. |
| Rank-three residuals | Seed 458220; 72 residuals obtained by perturbing a Bell-site identity times a rank-one two-site tail, including the unperturbed matrix-unit example. Each of the 62 with $q_3(R)<0$ received 28 projection candidates. The ten lowest ratios were refined by BFGS over the eight real coordinates of $L$. | Smallest refined ratio $2\gamma(Z)/[-q_3(R)]$ was 3.89362; a violation requires a ratio below one. The lowest normalized four-copy score in these ten refinements was 0.283673. Reconstructed energies agreed with (1) to within $1.45\times10^{-15}$ before normalization. |

For the equivariant ratio, $g$ is the line-line diagonal, $\beta$ the $|12\rangle$ diagonal in the qubit-qubit block, and $\theta$ the exchange matrix element between $|0i\rangle$ and $|i0\rangle$. Equivariance makes the two exchange entries equal. Optimizing the relative branch phase and scale gives a strictly negative flag precisely when $(2/3)|\theta|^2/(g\beta)>1$ for these frames. The comparison state is specified independently as a logical qutrit pair; realizing its matrix as a physical three-tail compression is a separate problem. The rank-three inputs include permutations of Wu and Zou's explicit construction $E_{01}\otimes E_{01}\otimes I_3/\sqrt3$. [Comparison states](flag-activation.md) · [Wu and Zou, Proposition 8.1](https://arxiv.org/abs/2608.02647)

The searches produced values consistent with zero or positive values on the sampled physical flags. The minimizations over starts and oblique projections are finite floating-point tests. Formulae (1)–(3) and the projection parametrization are algebraic.

## Replay

The runs used Python 3, NumPy 2.3.5 and SciPy 1.17.0 with single-thread BLAS. From the repository root run

```sh
cd checks/four-copy-werner/local-flag
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python flag_search.py --starts 72 --sweeps 85 --sec 95
python equivariant_search.py
python residual_search.py
```

The direct search stops after a sweep improves the conditional eigenvalue by less than $10^{-13}$. The equivariant-start search uses $2\times10^{-13}$ and at most 50 sweeps. Residual refinement uses SciPy BFGS with a limit of 80 iterations and gradient tolerance $5\times10^{-7}$. BLAS choices can affect near-zero values and iteration counts. [Flag optimizer and independent partial traces](../../checks/four-copy-werner/local-flag/flag_search.py) · [Equivariant starts](../../checks/four-copy-werner/local-flag/equivariant_search.py) · [Residual optimizer](../../checks/four-copy-werner/local-flag/residual_search.py)
