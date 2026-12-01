# Removing a single weight-three check at the four-copy qutrit Werner endpoint

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

**Theorem.** Put $H_d=I-|\Omega_d\rangle\langle\Omega_d|/2$, where $|\Omega_d\rangle=\sum_{i=0}^{d-1}|ii\rangle$. On four qutrits per party consider $H_3^{\otimes4}$, the partial transpose of the unnormalized Werner endpoint state. Its expectation is nonnegative on every vector of Schmidt rank at most two for which Alice's support lies in an eigenspace of a single qutrit Pauli of weight three. Bob is unrestricted.

Local Clifford operations, copy permutations and a Pauli translation put the check on the first three sites in the form $Z\otimes Z\otimes Z$, with Alice's eigenvalue equal to one. The fourth site is free. Each $H_d$ is invariant under $U\otimes\overline U$. The first three sites of Alice are spanned by the words
$p(a)=(a_1,a_2,-a_1-a_2)$ for $a\in\mathbb F_3^2$. Bob splits into three sectors indexed by the coordinate sum $t$ of his word. The operator preserves these sectors: every nonzero matrix element of $H_3^{\otimes3}$ shifts Alice and Bob by the same amount at each site. Projecting Bob onto a sector cannot raise the Schmidt rank.

### Equal syndromes

At $t=0$ both parties use the same words $p(a)$. Put $r(a)=a_1-a_2$ and define an isometry $E:\mathbb C^9\to\mathbb C^3\otimes\mathbb C^9$ by $E|a\rangle=|r(a)\rangle|a\rangle$. The three-site compression $K_0$ satisfies the exact identity

$$
K_0=\frac12(E\otimes E)^*(H_3\otimes H_9)(E\otimes E)
+\frac34\sum_{\substack{a\ne b\\r(a)=r(b)}}|a,b\rangle\langle a,b|.
$$

To verify it, distinct words $p(a),p(b)$ agree nowhere if $r(a)=r(b)$, and in exactly one place otherwise. In the first case their difference is a nonzero multiple of $(1,1,1)$. In the second, a nonzero ternary triple of sum zero with a zero coordinate is a permutation of $(0,1,2)$. Every off-diagonal entry of either operator vanishes unless it connects $|a,a\rangle$ and $|b,b\rangle$. Indeed changing between distinct Alice words changes at least two sites, at each of which Bob must have matched Alice on both sides of the matrix element. On this $|a,a\rangle$ block both terms before the diagonal correction have diagonal $1/8$, with off-diagonal entries $-1/8$ inside a class of $r$ and $1/8$ between classes. At $|a,b\rangle$ with $a\ne b$, the original diagonal value is $1$ within a class and $1/2$ between classes. The encoded term contributes $1/4$ and $1/2$, respectively.

Tensor the identity with the free-site $H_3$. The first summand is a local compression of $H_3\otimes H_9\otimes H_3$. Tomar's unrestricted three-copy theorem applies to these mixed local dimensions by restricting the first and last local factors of the dimension-nine theorem to three coordinate letters on both parties. The second is separable on the first three sites, so each product contraction of a Schmidt-rank-at-most-two vector leaves a vector of Schmidt rank at most two for the one-copy $H_3$. [Tomar, Theorems 1.1 and 1.2](https://doi.org/10.5281/zenodo.23992387)

### Unequal syndromes

The three-site compression in either nonzero syndrome is separable. We use Mishra and Senthilkumar's Proposition 14(a) for the logical Bell spectrum and Proposition 14(b) for the following consequence: a Bell-diagonal operator with spectrum the indicator of an affine Lagrangian plane is separable, up to normalization. In the present case the logical dimension is nine; the eigenvalues are indexed by ternary four-vectors. [Mishra and Senthilkumar, compression notes](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/compression-notes/NOTES.md)

For $t=1$ write the Bell label as $(q,p)\in\mathbb F_3^2\times\mathbb F_3^2$ with physical shift and phase labels $x=(q_1,q_2,1-q_1-q_2)$ and $z=(p_1,p_2,0)$. The physical phases are taken modulo simultaneous shifts by $(1,1,1)$; the logical symplectic form on label differences is $q\cdot p'-p\cdot q'$. The coset formula gives the integer-scaled eigenvalue

$$
24\lambda(q,p)=\sum_{j=0}^{2}(-1)^{c_j}2^{3-c_j},
\qquad c_j=\#\{i:x_i=0,\ z_i+j=0\}.
$$

Permuting the sites and applying independent symplectic shears $z_i\mapsto z_i+b_ix_i$ preserves the spectrum. After each operation subtract the third phase coordinate to return to the stated gauge. There are four orbits, distinguished by $24\lambda$. The following table counts intersections with three affine Lagrangian planes. The dimensions and vanishing of the symplectic forms on their directions follow directly from the displayed coordinates.

| $24\lambda$ | Orbit size | $P_1$ | $P_2$ | $P_3$ |
|---:|---:|---:|---:|---:|
| 0 | 18 | 0 | 0 | 0 |
| 12 | 27 | 9 | 0 | 0 |
| 18 | 9 | 0 | 0 | 3 |
| 24 | 27 | 0 | 9 | 6 |

Here $P_1=\{((0,2),p)\}$ and $P_2=\{((1,1),p)\}$ allow all $p$. The linear plane $P_3$ is $\{((a,-a),(b,b)):a,b\in\mathbb F_3\}$. Average each indicator under the symmetry group. On each orbit its average is the corresponding table entry divided by the orbit size. Multiplying those three averages by $36,36,54$ respectively and adding gives $24\lambda$ pointwise, as each row verifies. These symmetries take affine Lagrangian planes to affine Lagrangian planes; their averaged indicators remain separable by Proposition 14(b). Simultaneous negation of $x,z$ maps to the remaining syndrome $t=2$. Tensoring the resulting separable blocks with the one-copy endpoint proves the theorem.

The accompanying standard-library verifier `weight_three.py` compares all $9^4=6{,}561$ matrix entries in the equal-syndrome identity. It enumerates the unequal-syndrome orbits, verifies their spectral weights and multiplicities, and checks the separable decompositions exactly in integers for both syndromes.

Run from the repository root with Python 3.

- [weight_three.py](../../checks/four-copy-werner/weight_three.py) · `python3 checks/four-copy-werner/weight_three.py`
