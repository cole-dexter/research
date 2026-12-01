# The cubic term vanishes on every flat direction at a qubit wedge

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Mishra and Senthilkumar proved that each qubit spin-flip wedge is a critical zero with positive semidefinite Hessian on the variety of rank-two matrices. They obtained positive neighborhoods at generic qubit planes. Here we consider the exceptional planes as well. At four copies, every null direction of the Hessian has **zero cubic coefficient**. Any instability along a smooth rank-two curve with zero second-order variation must therefore appear at fourth or higher order. This statement is local and does not imply endpoint positivity. [Mishra and Senthilkumar, Propositions 15–17](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L594-L642)

**Set-up.** Let $Q=\operatorname{span}(|0\rangle,|1\rangle)$ in each physical qutrit and let $J$ be the real two-by-two skew matrix sending $|0\rangle$ to $|1\rangle$. For independent $a,b\in Q^{\otimes4}$, put $\Theta v=J^{\otimes4}\bar v$ and $C_0=a(\Theta b)^*-b(\Theta a)^*$. Let $M$ act on vectorized matrices as $(I-|\Omega_3\rangle\langle\Omega_3|/2)^{\otimes4}$. Factor $C_0=A_0 B_0^*$ with both factors of full column rank two and with all rows outside $Q^{\otimes4}$ zero. Use the ordinary real Taylor expansion of
$$
F(A,B)=\langle\operatorname{vec}(AB^*),M\operatorname{vec}(AB^*)\rangle.
$$
Every smooth rank-two curve near $C_0$ has a smooth local factorization, for example by an invertible two-column minor. At this point $F$ and its differential vanish and its real Hessian is positive semidefinite, by the cited wedge result. These assertions also follow by pullback along the factorization map from the rank-two stratum.

**The full mask has positive curvature.** Split rows of variations $(X,Y)$ of $(A,B)$ into masks $S\subseteq[4]$, according to the exact sites with letter $2$. The torus of simultaneous local conjugations by $\operatorname{diag}(1,1,e^{i\theta_i})$ preserves $M$, fixes the base factors and acts on both factors in mask $S$ by the character $e^{i\sum_{i\in S}\theta_i}$. The real Hessian kernel decomposes by masks since different indicators give distinct real torus representations up to sign. For variations entirely on the full mask, $X B_0^*$ and $A_0 Y^*$ have disjoint supports. Both consist of matrix units with differing row and column letters at every site. Hence the Werner tensor map fixes each of them. The coefficient at order two is
$$
\|X B_0^*\|_F^2+\|A_0 Y^*\|_F^2+
2\operatorname{Re}\langle M C_0,XY^*\rangle.
$$
Here $XY^*$ is supported solely on the diagonal entry $2222,2222$. The corresponding entry of $M C_0$ is $(-1/2)^4\operatorname{Tr}C_0=0$. Indeed $C_0=(ab^T-ba^T)(J^{\otimes4})^*$ is the product of a skew-symmetric and a symmetric matrix. Thus the displayed coefficient is strictly positive for nonzero $(X,Y)$ of full mask. No component of a Hessian-null vector can have that mask.

**The character constraint.** Restrict the homogeneous cubic Taylor polynomial at $(A_0,B_0)$ to the real Hessian kernel, and complexify its multilinear form. Each scalar monomial carries a sum of three characters with signs according to conjugation. Invariance requires
$$
\pm {\bf1}_S \pm {\bf1}_T \pm {\bf1}_U=0
$$
as integer vectors, including the possibility of empty masks. For a nontrivial relation, one indicator is the sum of the other two, which therefore have disjoint supports. Consequently the union of all three masks is one of those masks. Every term in the restricted polynomial omits at least one site.

Fix an omitted site $i$. For any variation supported on masks avoiding $i$, the whole factorized line $(A_0+zX)(B_0+zY)^*$ stays inside $Q$ on both sides at that site. Its endpoint energy is nonnegative for every real $z$. In fact the compression of the one-site operator to $Q\otimes Q$ is locally unitarily equivalent to the symmetric projector, which is separable by its Haar product-vector resolution. Contraction against each such product gives a Schmidt-rank-at-most-two test on the other three copies, where the endpoint is known. [Three-copy endpoint](https://doi.org/10.5281/zenodo.23992387)

On the Hessian kernel the constant, linear and quadratic coefficients vanish. Nonnegativity for small real $z$ of either sign forces the cubic coefficient to vanish on this entire omitted-site subspace. Polarization, or coefficient comparison in homogeneous coordinates on its complexification, eliminates each cubic term supported there. Since every candidate cubic term omitted some site, the full restricted cubic is zero. For a curved factor path, the cubic coefficient also contains the mixed Hessian of the tangent with the acceleration. This vanishes for a Hessian-null tangent, and the differential on the third derivative vanishes by criticality. Thus the conclusion holds intrinsically on the rank-two stratum.

The fourth-order coefficient can contain products of characters on complementary pairs covering all four sites. The cubic argument leaves those terms undetermined. [Exact four-mask arithmetic check](../../checks/four-copy-werner/first-loss/check_wedge_masks.py)
