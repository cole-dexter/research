# A local invariant flag for the four-copy qutrit Werner endpoint

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

The endpoint is nonnegative for every complex rank-at-most-two matrix whose slices have a common complete invariant flag at any one of the four sites. With only one proper invariant subspace at a site, a counterexample exists in this class exactly when it exists in an explicit family of two diagonal blocks of rank one each. This leads to a three-copy rank-three problem and to an exact certificate for its complex spin-equivariant filters. The unrestricted four-copy endpoint, and even the general two-block family, remain open.

Let $H=I-|\Omega_3\rangle\langle\Omega_3|/2$ with $\Omega_3=\sum_{a=0}^2|aa\rangle$. Write $q_n(C)$ for the expectation of $H^{\otimes n}$ on the unnormalized vectorized matrix $C$, with $xy^*$ vectorized as $x\otimes\bar y$. Then $W_n=(I-F/2)^{\otimes n}$ is the partial transpose of $H^{\otimes n}$. The three-copy theorem gives $q_3(Y)\ge0$ for every complex $Y$ of rank at most two. [Tomar, three-copy result and certificate](https://doi.org/10.5281/zenodo.23992387) · [MacCormack and Bao, three-copy theorem](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner)

## Removing blocks above a common invariant subspace

Fix one physical site. For each choice of a row and column word on the other sites, form its $3\times3$ coefficient matrix on the chosen site. A common flag is a nested family of subspaces invariant under all these matrices. Choose an orthonormal basis adapted to the flag, using the same basis on the row and column spaces. In this basis write $C=(C_{ab})_{a,b=0}^2$, where each block is a $27\times27$ matrix. The exact expansion is
$$
 q_4(C)=\sum_{a,b}q_3(C_{ab})-\frac12q_3\!\left(\sum_a C_{aa}\right).
$$
Each block has rank at most two. For a block upper-triangular $C$, dropping all strictly off-diagonal *flag blocks* therefore decreases or preserves $q_4$ and preserves the trace appearing in the second term. The block-diagonal matrix has rank at most $\operatorname{rank}C$. For example, conjugating by a diagonal scaling with successive powers of a parameter tending to zero removes the upper blocks in the limit, and the rank bound is closed.

For a complete flag, at most two diagonal blocks survive. If two survive, call them $D,E$. Each has rank one and their contribution to $q_4$ is $q_3(D-E)/2\ge0$. A single nonzero block contributes $q_3(D)/2\ge0$. The zero matrix poses no exception. This proves the complete-flag assertion, including simultaneous triangularization in a nonorthogonal basis since its invariant flag has an adapted orthonormal basis.

For a single proper invariant subspace, the remaining split is $1\oplus2$ up to reordering. If only one flag block survives, the test has local qubit support at this site in both laboratories. The restriction of $H$ to the same two local levels in both laboratories is separable. Indeed its partial transpose is $I-F/2$ on the qubit pair and the operator itself is locally equivalent to the symmetric projector, a Haar average of matched pure products. Contraction with these products reduces to three-copy tests of rank at most two. Thus a negative value requires two nonzero flag blocks. The rank bound makes them both rank one. Write their entries as
$$
 C_{00}=a_0 b_0^*,\qquad C_{ij}=a_i b_j^*\quad(i,j=1,2),\qquad C_{0i}=C_{i0}=0\quad(i=1,2).
$$
The six vectors on the remaining three qutrits are arbitrary. Every matrix so constructed has rank at most two.

## Exact residual identity

Set $Z=a_0b_0^*-a_1b_1^*-a_2b_2^*$ and $z=a_1\otimes b_2-a_2\otimes b_1$. Then
$$
 q_4(C)=\frac12 q_3(Z)+\langle z,W_3 z\rangle .
$$
To check the identity, expand the preceding block formula. Subtracting $q_3(a_1b_1^*+a_2b_2^*)$ from $\sum_{i,j=1}^2q_3(a_i b_j^*)$ leaves the two crossed diagonal expectations and their interference in $\langle z,W_3z\rangle$. This uses partial transpose with the same coordinate conjugation as in the vectorization convention. Equivalently, on the auxiliary qutrit pair put $Q=I-|0\rangle\langle0|$, $V=|00\rangle\langle00|+Q\otimes Q$, $e=|00\rangle-|11\rangle-|22\rangle$ and $f=|12\rangle-|21\rangle$. The calculation is the matrix identity
$$
 V-|\Omega_3\rangle\langle\Omega_3|/2=|e\rangle\langle e|/2+(|f\rangle\langle f|)^\Gamma.
$$
Since $W_3\succeq I/8$, a negative test requires a rank-three $Z$ with strictly negative $q_3(Z)$. A characterization of low-rank matrices in the full traceless projection kernel excludes even a neighborhood of the most negative normalized rank-three residuals. For the remaining $Z$, a four-dimensional real generalized eigenvalue gives the exact least cost of the exterior product after fixing the rank-one scalar block. [Rank classification and its application](low-rank-kernel.md) · [Exact optimization and numerical tests](flag-optimization.md)

## Scope of the certified cases

- The endpoint is nonnegative if $a_1b_1^*+a_2b_2^*$ is normal and its two nonzero eigenvalues have arguments within $\pi/3$ of one another. For a partial trace positive up to phase there is a strictly positive bound proportional to the product of its two singular values. [Proof](flag-branch.md)
- The entire family is nonnegative when both residual filters intertwine the logical $1\oplus2$ representation of $\mathrm{SU}(2)$ with its third tensor power on the physical qutrits. The two filters are independent and complex. An integer certificate and an exact rational replay cover every such filter. [Proof and certificate](flag-equivariant.md)
- There are explicit positive-definite auxiliary qutrit states with strict one-copy undistillability that give a negative value with the same flag. One such state stays an explicit positive distance from every normalized single-filter output of the physical three-copy Werner state. Shor, Smolin and Terhal previously established activation at the same endpoint and dimensions. This calculation identifies which tests a putative physical three-copy residual must pass. [Activators, priority and the filter obstruction](flag-activation.md)
- A positive-partial-transpose test state rules out extending the equivariant certificate to a decomposition into a positive operator and a partial transpose of a positive operator on the full space of filter coefficients. This obstruction already occurs with one residual Werner copy. [Exact obstruction](flag-ppt.md)

A mixed-party grouping argument gives positivity if two sites distinguish the two branches, even when one distinction is made by Alice and the other by Bob. It also gives a quantitative necessary overlap at three sites for every negative Schmidt test. [Grouping and overlap bounds](distinguishing-sites.md)

Lean verifies the full degree-versus-rank lower bound for sums of complex tensor products. It also checks the finite Jordan-count inequality used in the rank classification and the scalar estimates used for the explicit activators. The geometry and the integral matrix certificates have separate written proofs and replays. [Formal rank bound](../../proofs/four-copy-werner/LocalDegree.lean) · [Formal scalar and finite estimates](../../proofs/four-copy-werner/FlagBounds.lean)

A separate argument proves the unrestricted four-copy sign on pairs of support planes that each correct a single-site erasure. It permits biased one-site marginals and gives a test for nearby planes. [Erasure-correcting planes](erasure-planes.md)
