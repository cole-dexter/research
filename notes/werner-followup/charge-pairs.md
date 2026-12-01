# Two coherent Weyl charges and a three-charge PPT obstruction

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Use the logical $\mathbb C^3\otimes\mathbb C^{27}$ coordinates, normalized Bell projectors $Q_{u,v}$ and residual observables $M_\chi$ in the [fixed-charge note](weyl-dual.md). For distinct global charges $\chi,\psi$, choose a phase $\zeta$ so $L=W_\chi-\zeta W_\psi$ has rank two. Such a phase exists because $W_\chi^*W_\psi$ is a nontrivial qutrit Weyl up to phase and has three distinct eigenvalues. Given logical unit vectors $x,y\in\mathbb C^{27}$, the physical matrix $C=L\otimes xy^*$ has rank two. Its normalized endpoint expectation is

$$
\frac{q_4(C)}{\|C\|_F^2}
 =\frac12\langle xy^*,(M_\chi+M_\psi)(xy^*)\rangle .
$$

The two distinct normalized collective Weyls are orthogonal, and $M$ preserves their respective charges. Equal squared coefficient moduli therefore give the displayed average.

## Exact lower bounds

The same bounds hold for the expectation of the averaged observable on **every normalized PPT residual state**.

| Charges | Representative pair | Certified lower bound |
|---|---|---:|
| One zero | $(0,0),(1,0)$ | $1/24$ |
| Nonzero and opposite | $(1,0),(2,0)$ | $0$ |
| Linearly independent | $(1,0),(0,1)$ | $1/16$ |

The opposite-pair bound is attained by $x=y=27^{-1/2}\sum_{w\in\mathbb F_3^3}|w\rangle$. Its Bell distribution is uniform over $v=0$; summing the two observables on this support gives zero. The other two entries are certified positive margins. The classification uses a common local change of Weyl frame and unordered charges. The determinant-one label maps suffice for unordered independent pairs: switching their order changes the determinant sign.

For each representative, average the residual Bell probabilities over site permutations and all common $GL(2,3)$ label transformations preserving the **set** of two charges. The unitary and conjugate-unitary implementation and preservation of PPT are the same as in the fixed-charge proof. The [certificate data](../../checks/four-copy-werner/dual-rank/pair_rays.json) specify rational positive weights and rank-one PPT tests. For a test ray $\sum_w(a_w+i\sqrt3\,b_w)|w,-w\rangle$ put $t=u-w$ and $m=v\cdot(w-t)\bmod3$. Its expectation on $54Q_{u,v}^\Gamma$ is

$$
\sum_w \big[(3\mathbf1_{m=0}-1)(a_w a_t+3 b_w b_t)
 + 3(\mathbf1_{m=2}-\mathbf1_{m=1})(a_w b_t-b_w a_t)\big].
$$

The [checker](../../checks/four-copy-werner/dual-rank/charge_pairs.py) verifies each orbit sum of the averaged observable minus the proposed bound dominates the corresponding weighted sum of ray tests. It checks all 18, 14 and 34 orbits respectively. Since every ray test has nonnegative expectation in the partially transposed residual state, the bounds follow.

## Interference from three collinear charges

Take $L=(I+X-2X^2)/\sqrt{18}$. It has Hilbert–Schmidt norm one and exactly two nonzero singular values: its eigenvalue on the uniform vector vanishes. Its three squared collective Bell amplitudes are $(1/6,1/6,2/3)$ on $(0,0),(1,0),(2,0)$. For $C=L\otimes xy^*$ the residual observable is the same weighted average of $M_\chi$.

There exist residual states with positive partial transpose on which this observable is negative. One example also passes the computable cross-norm, or realignment, criterion (CCNR).

| Residual Bell-diagonal state | PT block rank | Expectation | $\sum_\xi|\widehat p(\xi)|$ |
|---|---:|---:|---:|
| Six occupied orbits | 9 | $-9/1600$ | $(30.90770,30.90771)$ |
| Ten occupied orbits | 20 | $-9/2144$ | $(26.68136,26.68138)$ |

The [checker](../../checks/four-copy-werner/dual-rank/charge_pairs.py) lists each orbit representative and its total mass. Each label within an orbit receives equal probability. In the partially transposed Bell-diagonal state, the sum of Alice and Bob's two residual position labels is conserved. The 27 blocks are permuted transitively by a simultaneous position translation, as two is invertible in $\mathbb F_3$. The block of sum zero is real in both examples by $v\mapsto-v$ symmetry. Exact rational elimination of that block proves positivity.

Here $\widehat p$ is the unnormalized symplectic Fourier transform of the normalized Bell probabilities $p$. The Bell-diagonal state's operator Schmidt coefficients are $|\widehat p(\xi)|/27$ in the orthonormal Weyl operator bases. CCNR gives the necessary condition $\sum_\xi|\widehat p(\xi)|\le27$ for separability. The checker encloses every modulus using integer square roots before summing the bounds.

The two examples rule out proving the three-charge inequality solely from PPT, even when supplemented by CCNR. A genuine negative four-copy test in this family would require a residual **product vector** with negative expectation. The [projected Choi certificate](filtered-choi.md) now proves a sharp minimum of zero for this weighted product family.

## Replay

The package contains [fixed_charge.py](../../checks/four-copy-werner/dual-rank/fixed_charge.py), [charge_pairs.py](../../checks/four-copy-werner/dual-rank/charge_pairs.py) and [pair_rays.json](../../checks/four-copy-werner/dual-rank/pair_rays.json). Run `python3 checks/four-copy-werner/dual-rank/charge_pairs.py` from the repository root. The checker uses only the Python standard library and requires no numerical solver.

For a numerical test of the remaining product family, fix a unit residual dyad $xy^*$ and take the nine expectation values $h_\chi=\langle xy^*,M_\chi(xy^*)\rangle$. The twelve-line theorem computes the minimum over every rank-two logical factor $L$ by compressing the three diagonal entries on each affine line to the plane $z_0+z_1+z_2=0$. Alternating this exact logical update with least-eigenvector updates on the residual factors gave a minimum within $2\times10^{-16}$ of zero in 55 starts with seed 421 and at most 150 iterations per start. This floating-point search found no strictly negative candidate beyond rounding error. Its scope is $C=L\otimes xy^*$ and it supplies no lower bound. The projected Choi certificate resolves the particular weight triple above. General logical factors allow other weights. [Numerical replay with NumPy](../../checks/four-copy-werner/dual-rank/logical_product_search.py) · [Twelve-line theorem](../../papers/qutrit-bell-schmidt-number.md) · [Which physical matrices can have line-free charge support](charge-support.md)

## Arbitrary residual matrices on a full line

A collective Clifford change of frame puts a chosen line in the form $(a,k)$ for $k=0,1,2$. In the decoded position basis its physical coefficient matrix is
$$
 C=\sum_{t=0}^2 |t+a\rangle\langle t|\otimes D_t,\qquad
 \operatorname{rank}C=\sum_{t=0}^2\operatorname{rank}D_t .
$$
Indeed the right subspaces of the three blocks are orthogonal and the three left subspaces are orthogonal. Thus every rank-two matrix on a line has either one occupied residual block of rank two or two occupied rank-one blocks. In a single block the row and column physical parity syndromes differ by $a$. For $a\ne0$ the existing theorem for mismatched syndromes proves nonnegativity. The matched single block is among the remaining cases. [Syndrome theorem](weight-four.md#exact-positivity-in-both-mismatched-syndromes)

In the two-block case the residual dyads can be independent. A simultaneous cyclic relabeling puts the occupied indices at $0,1$, and reflection identifies offsets one and two up to relabeling. This gives the two classes $a=0,1$. For fixed right residual vectors the normalized minimum over the two left factors, including their relative amplitudes, is a least eigenvalue on $\mathbb C^{54}$. The residual coefficient in charge $(a,k)$ is $(D_0+\omega^{-k}D_1)/3$. The program alternates the two laboratory optimizations and replays each new minimum on the decoded $81\times81$ physical matrix by summing all 16 partial-trace terms. With seed 1291, 85 starts per class and at most 90 alternations, the lowest replay in each class was within $10^{-12}$ of zero. The search supplies no sign certificate for either class. [Numerical search and physical replay](../../checks/four-copy-werner/dual-rank/three_charge_blocks.py)
