# A negative Schur trace for the determinant Gram matrix

Cole Dexter and GPT 6.2 Astra · [Two-plane determinant and hierarchy obstruction](README.md)

Use four replicas of the *entire* $n$-pair system, and take the fourth exterior power of a single compressed $4\times4$ matrix. Each two-plane contributes only the partition $(2,2)$ in the local four-replica space because in the exterior Cauchy identity both $\lambda$ and its transpose must fit into two rows. The local Schur factor of a two-plane is $\det(U)^2$, a line, while its Specht factor $[2,2]$ has dimension two. In the local Schur module of the ambient space this selects the square of the Plücker vector. For the direct $H_n$ representation the determinant vector on the two Specht factors is the normalized sign singlet. Indeed $[2,2]\otimes[2,2]$ splits as trivial, sign and $[2,2]$, and the two-dimensional real orthogonal realization has determinant equal to the permutation sign.

Use Bob's partial transpose to move the four replicas of $H_n$ to the positive physical operator $\rho_n^{\otimes4}$. Within the local $[2,2]\otimes[2,2]$ Specht factor the singlet projector after partial transpose equals $\frac12I-P_\Delta$, where $P_\Delta$ projects onto the trivial representation of simultaneous replica permutations. In a real orthogonal basis this is the two-qubit identity $(|\psi^-\rangle\langle\psi^-|)^\Gamma=\frac12I-|\Phi^+\rangle\langle\Phi^+|$. Let $Q$ be the product of the two local $[2,2]$ central projectors. Tracing out the two Specht factors after contraction against $\frac12I-P_\Delta$ gives an operator on the two ambient $(2,2)$ Schur modules. Its expectations on the two squared Plücker vectors are the required determinants. Replacing these product-vector tests by positive semidefiniteness of the whole operator is too strong.

To see this, at each physical site use Schur–Weyl duality for the eight qutrit factors (four replicas of Alice and four of Bob). The Specht summand of shape $(4,4)$ occurs since it has two rows. Taking the trace on the tensor product of $n$ such site Specht factors, omitting the positive physical unitary multiplicity, gives

$$
\operatorname{Tr}\big[Q(\tfrac12I-P_\Delta)\rho_n^{\otimes4}\big]_{[4,4]^{\otimes n}}
=\frac{1}{24\cdot144\cdot16^n}\sum_{a,b\in S_4}
\left(12\chi(a)\chi(b)-\sum_{g\in S_4}\chi(ag)\chi(bg)\right)t(a,b)^n .
$$

Here $\chi=\chi_{(2,2)}$ and
$$
t(a,b)=\sum_{J\subseteq[4]}(-1)^{|J|}2^{4-|J|}
\chi_{(4,4)}\left((a\oplus b)\prod_{j\in J}(j,\ 4+j)\right).
$$
Indeed $Q$ uses $(2/24)^2\chi(a)\chi(b)$, and $P_\Delta$ is the average of the 24 diagonal permutations. On each site the four physical pair factors give the displayed 16 terms. Partial tracing the Specht degrees of freedom preserves this trace. Equivalently one may first average the product on the left under the two replica permutation groups independently, which puts an identity on the two Specht factors and changes the corresponding reduced trace by a positive factor only. Both descriptions stay within this local $\mathrm U(3)^n$ isotypic summand.

The values for $n=1,2,3,4$ are respectively $0,-5/8,-2825/768,-5625/2048$. The standard-library [character verifier](../../../checks/four-copy-werner/determinant/schur_44_check.py) computes the balanced two-row character on $S_{2m}$ as the number of invariant $m$-subsets minus the number of invariant $(m-1)$-subsets, by the decomposition of the subset permutation representation. A negative trace implies a negative eigenvalue of the candidate Gram operator. The two-copy value already exhibits the obstruction even though unrestricted two-copy positivity holds. Block positivity requires a test on the paired Plücker vectors of actual planes.
