# The one-site structure of the heavy product zeros

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Use the collective-qutrit and residual-three-qutrit coordinates in each laboratory. Fix a logical Weyl line and a singular matrix $L$ on it with squared coefficient magnitudes proportional to a permutation of $(4,1,1)$. Write $a$ for the charge of its largest coefficient. For a nonzero residual dyad $R=xy^*$ define two operators in the original physical coordinates,
$$
 C=\operatorname{decode}(L\otimes R),\qquad
 Y=\operatorname{decode}(W_a\otimes R).
$$
Then $q_4(C)=0$ **if and only if** $Y$ has an identity factor at a physical site. In that event $C$ itself is a scalar multiple of an orthogonal two-plane projector on that site tensored with a spectator dyad $gh^*$ on the other three sites. The two vectors $g,h$ can be entangled. For each fixed heavy charge the exact locus of residual dyads, up to nonzero scalar, consists of 36 disjoint copies of $\mathbb{CP}^2\times\mathbb{CP}^2$. This describes line contacts of the [collective-product theorem](collective-product.md).

## Identification from the measured support

In a representative horizontal line write $a=(k,l)$ and a residual Weyl label as $(u,v)\in\mathbb F_3^3\times\mathbb F_3^3$. Its corresponding physical Weyl string in $Y$ has four shift and four clock coordinates
$$
 w(u)+k\mathbf1,\qquad z(v)+l\mathbf1,\qquad
 w=(u_1,u_2,u_3,-\textstyle\sum_j u_j),\quad
 z=(v_1,v_2,v_3,0)-(\textstyle\sum_j v_j)\mathbf1 .
$$
At equality, the residual support certificate forces every nonzero Weyl coefficient of $R$ to have a site $i$ where $w_i+k=z_i+l=0$. The site may initially depend on the coefficient. The three representative allowed sets have 274, 273 and 274 labels, for the axial nonneutral heavy charge, axial neutral heavy charge and off-axis heavy charge respectively. The remaining lines and placements follow by the sitewise symmetries of the collective-product coordinates. [Exact contact weights and support](product-equality-contacts.md)

Such a physical Weyl string has an identity at site $i$. Therefore their sum $Y$ belongs to $K_4$, the linear span of strings with at least one identity. Since $W_a$ is unitary and $R$ is a nonzero dyad, $Y$ has matrix rank three. The minimum-rank classification in $K_4$ now gives a *common* identity site for the entire matrix:
$$
 Y=I_i\otimes gh^*.
$$
The site is unique. Identities at two distinct sites would give an identity factor of dimension nine and a nonzero operator of rank at least nine. [Minimum-rank classification for $K_n$](low-rank-kernel.md)

Conjugation by a collective Weyl acts on $Y$ by a scalar because it acts by a scalar on $W_a$. The two generators are the fourfold products of the physical shift and clock (up to immaterial phase). Thus $gh^*$ is a simultaneous eigenoperator for conjugation by the three-site products $X_{-i}$ and $Z_{-i}$. Its range and adjoint range are each one-dimensional, so $g$ and $h$ themselves are simultaneous eigenvectors of those two commuting unitaries.

After removing the heavy charge on the right, $LW_a^*$ is a polynomial $b_0 I+b_1D+b_2D^2$ on the logical qutrit with $D^3=I$ and $|b_0|=2|b_1|=2|b_2|$. Singularity gives an eigenvalue $z$ of $D$ with $b_0+b_1z+b_2z^2=0$. Equality in the triangle inequality forces $b_1 z=b_2z^2=-b_0/2$. The polynomial is therefore $3b_0/2$ times the orthogonal projector away from the $z$ eigenspace. The physical lift of $D$ is a product of a one-site Weyl on $i$ and a collective Weyl on the other three sites. On $g$ the latter acts by a phase. Applying the polynomial in this lift to $I_i\otimes gh^*$ consequently gives
$$
 C=cP_i\otimes gh^*,\qquad P_i=P_i^*=P_i^2,\qquad \operatorname{rank}P_i=2 .
$$
This argument proves sufficiency whenever $Y$ has the common identity factor: $q_4(C)$ is the product of the one-site and three-site energies, and the one-site energy of $P_i$ is $\|P_i\|_F^2-|\operatorname{Tr}P_i|^2/2=0$.

## The projective components

The commuting three-site shifts and clocks have nine simultaneous eigenspaces of dimension three. Indeed the averaging projector for each character has trace $27/9$, because every nonidentity member of the nine-element Weyl group has zero trace. For a fixed site choose an eigencharacter for $g$. Its quotient by the eigencharacter for $h$ must equal the prescribed conjugation character of $W_a$, fixing the character of $h$. Conversely, any two nonzero vectors in those respective eigenspaces give $I_i\otimes gh^*$ with exactly that collective conjugation character. The corresponding charge space in decoded coordinates is $W_a\otimes M_{27}$, since the nine logical Weyls have distinct characters under shift and clock conjugation. The residual coefficient has rank one by the rank of the tensor product. The choices are therefore a projective plane of vectors and a projective plane of covectors. Distinct eigenspaces give disjoint choices; uniqueness of the identity site separates the four choices of site. This proves the component count $4\cdot9=36$.

## The sampled stabilizer Hessians and their flat directions

There is a short independent check for the specific 289 sampled contacts. If $y$ is a stabilizer vector and $x=W_r y$, the Weyl support of $xy^*$ is exactly the 27-element coset $r+G$ of the maximal commuting stabilizer space $G$. This follows by translating the group-average formula for $yy^*$. Directly checking the four physical identity tests at the heavy charge gives a unique common site in **each of 288 cases**. At each offset, every physical site occurs 36 times. The one remaining contact has neutral-absent logical coefficients $(0,1,1)$ and residual support consisting of all translations with zero clock. Its residual dyad is a scalar multiple of a Fourier-basis projector, because translations are diagonal in that basis.

For this neutral case, each of the three collective Fourier modes together with the fixed residual Fourier vector decodes into a product of four Fourier vectors. Indeed $t=\sum_i z_i$ and $u_j=z_j-t$ in terms of the physical word $z$. The phase of a collective and a residual Fourier character is thus linear in the four physical letters. Two different collective modes differ at every site. At the stated neutral contact $L$ is traceless, diagonal in those modes and of rank two, so its range is contained in local qubits at every site.

Mishra and Senthilkumar had already established criticality at every projector times a spectator dyad in Proposition 17. Together with their Theorem 12, it gives the transverse Hessian at the heavy stabilizer examples after the physical factorization: the spectator is a pure three-qutrit stabilizer state, and its three one-site marginals are maximally mixed because it is an eigenvector of both three-site shift and clock. The tripartite stabilizer decomposition of Looi and Griffiths therefore makes it locally unitarily equivalent to the three-qutrit GHZ state. The one-qutrit parties and mixed marginals exclude a singleton or an EPR pair factor. Mishra and Senthilkumar's Theorem 16(a) and signed-GHZ calculation also cover the neutral example, with real nullity 74. [Projector cores and the GHZ neighborhood](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L608-L641) · [Strict GHZ anchors](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L427-L454) · [Signed-GHZ calculation](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L1675-L1689) · [Tripartite stabilizer decomposition](https://doi.org/10.1103/PhysRevA.84.052306)

The existing neighborhood theorem covers the heavy projector times an arbitrary pure spectator on each side, and covers the light case by its four local qubits. It therefore also excludes an instability of order three or higher near any of these sampled zeros. For example, in a full-column factor chart $C_0=UV^*$ and real direction $(A,B)$ the cubic coefficient is
$$
 2\operatorname{Re}\langle M(AV^*+UB^*),AB^*\rangle ,
$$
where $M$ is the physical four-copy Hermitian form. If the tangent lies in the Hessian kernel, constant, linear and quadratic terms vanish. Nonnegativity for both signs of the real curve parameter then forces the cubic to vanish. This includes arbitrary mixtures of null directions. The independent stabilizer Hessian calculation supplies the ranks and signatures of those quadratic forms. [Neighborhood theorem with arbitrary pure spectators](qubit-plane-neighborhoods.md) · [Stabilizer Hessian certificate](stabilizer-factor-hessian.md)

From the repository root run `python3 checks/four-copy-werner/stabilizer-hessian/check_site_factors.py`. The calculation uses NumPy integer arrays and requires no floating-point diagonalization. [Physical-site checker](../../checks/four-copy-werner/stabilizer-hessian/check_site_factors.py)
