# Four-copy Werner positivity for an arbitrary collective factor and a residual dyad

Cole Dexter and GPT 6.2 Astra · Technical note · December 1, 2026

**Theorem.** Decode each laboratory's four qutrits as a collective qutrit and three residual qutrits. For every complex $3\times3$ matrix $L$ of rank at most two and arbitrary $x,y\in\mathbb C^{27}$, the physical matrix $C=L\otimes xy^*$ satisfies $q_4(C)\ge0$. The minimum on unit inputs in this family is zero. The collective matrix can have all nine Weyl coefficients nonzero. The four-copy endpoint for arbitrary rank-two matrices remains open.

The [physical equality example](filtered-choi.md) uses $L=I+X-2X^2$. The earlier [two-charge and PPT calculations](charge-pairs.md) exhibit a residual PPT state that passes realignment and gives negative expectation even at those particular weights. The proof below adds tests on a qutrit pair selected locally inside the residual systems.

## From nine collective charges to two disks

Write $L=\sum_{\chi\in\mathbb F_3^2}c_\chi W_\chi$ in the qutrit Weyl basis. For any fixed nonzero residual dyad $S=xy^*$, the normalized physical energy is the average of $\langle S,M_\chi S\rangle/\|S\|_F^2$ with probabilities $p_\chi=|c_\chi|^2/\sum_\eta|c_\eta|^2$. This follows from orthogonality and invariance of the collective charge spaces. Thus the logical observable tested at this $S$ is Bell diagonal. The [twelve-line theorem for one qutrit pair](../../papers/qutrit-bell-schmidt-number.md) reduces nonnegativity for all rank-at-most-two $L$ to the same question on each affine Weyl line. In this argument the residual vectors stay fixed.

On a line, multiplying the logical matrix on the left by a Weyl and choosing phases gives $c_0 I+c_1U+c_2U^2$ up to a unitary factor, for a Weyl $U$ with three distinct eigenvalues. A zero eigenvalue therefore imposes the triangle inequalities on $|c_i|$. Conversely, any three lengths forming a triangle admit phases for which the matrix is singular. With normalized squared lengths $p$ the region is precisely the disk

$$\sum p_i=1,\qquad \sum p_i^2\le\tfrac12.$$

Indeed Heron's product for side lengths $a,b,c$ equals $(a^2+b^2+c^2)^2-2(a^4+b^4+c^4)$. Local Clifford changes and whole-state conjugation reduce the twelve lines to $(k,0)$ through zero and $(k,1)$ away from zero, with $k=0,1,2$. The first kind permits exchanging the two nonzero charges. The second permits all six permutations by label maps $(x,y)\mapsto(dx+ey,y)$ with $d=\pm1$. [Physical coordinates and unitary implementation](weyl-dual.md)

## Three valid tests on the residual state

Use normalized residual Bell vectors $b_{u,v}=27^{-1/2}\sum_j\omega^{v\cdot j}|j+u,j\rangle$, where $u,v,j\in\mathbb F_3^3$. Write $w=(u_1,u_2,u_3,-\sum u)$, $z=(v_1,v_2,v_3,0)-(\sum v)\mathbf1$. In collective charge $(k,l)$ the Bell eigenvalue is $h_{k,l}(u,v)=(-1/2)^{\#\{i:w_i+k=z_i+l=0\}}$.

A separable residual state may be dephased by correlated local Weyls without changing the measured probabilities. For selected inequalities we also project each local residual space onto a three-dimensional stabilizer code. Specify two independent commuting stabilizers $i,j$ and choose $a,b\in\langle i,j\rangle^\perp$ with symplectic pairing $[a,b]=1$, where $[s,t]=s_u\cdot t_v-s_v\cdot t_u$. Fix a Bob code and choose Alice's stabilizer eigenvalues to select one syndrome $([i,s],[j,s])$. Compression of $W_s$ between these codes vanishes at other syndromes. For the surviving syndrome the Weyl maps one code unitarily onto the other, so projection of $b_s$ has squared norm $3/27=1/9$. Its normalized vector is a qutrit Bell state with label $q=([a,s],[b,s])$ in suitable code bases. To see the labeling, choose a reference displacement in the syndrome with both logical pairings zero. Subtracting it leaves a Weyl in $\langle i,j\rangle^\perp$, whose action depends up to phase only on the quotient by $\langle i,j\rangle$. The logical coordinates given by the two pairings are a symplectic rotation of the coordinates in $a,b$. This choice of origin and basis is possible for each witness separately. The unnormalized logical weights are therefore proportional to the sums over the nine surviving labels per bin. This use of local stabilizer projection follows the standard syndrome and coset description. [Popp, Sutter and Hiesmayr, Theorem 8](https://arxiv.org/abs/2408.02383)

The certificate uses three types of linear inequalities, each valid on every separable residual state.

* A **partial-transpose test** has values $54\langle b_{u,v}|(|R\rangle\langle R|)^\Gamma|b_{u,v}\rangle$ for $R=\sum_xr_x|x,-x\rangle$, $r_x\in\mathbb Z+i\sqrt3\,\mathbb Z$. The contribution of $x$, with $y=u-x$, is $2\operatorname{Re}(\overline{r_x}r_y\omega^{v\cdot(x-y)})$. Bell dephasing preserves separability.
* A **projected Choi test** in the selected syndrome has values $2\mathbf1_{f(q)=f(q_0)}+\mathbf1_{f(q)=f(q_0)+d}-3\mathbf1_{q=q_0}$, for a nonzero ternary linear functional $f$, cell $q_0$ and $d=\pm1$. Its values are zero off the syndrome. Displacement and Clifford change of basis give these versions of the cyclic qutrit Choi witness. [Elementary positivity proof and Lean scope](filtered-choi.md)
* A **projected realignment test** uses the Fourier transform $\widehat t(f)=\sum_qt_q\omega^{q\cdot f}$ of the nine selected logical Bell weights. The separable realignment inequality is $\sum_f|\widehat t(f)|\le 3\sum_qt_q$, since the Bell-diagonal operator Schmidt coefficients are $|\widehat t(f)|/3$. Each choice of nine unit phases yields a linear inequality by replacing each modulus with a real part. The files store all nine phases, or the equivalent four opposite-frequency pairs after taking out the zero frequency. Their moduli and scales are checked exactly. [Chen and Wu, realignment criterion](https://arxiv.org/abs/quant-ph/0205017)

## Covering the continuum with rational inequalities

For an integer weight triple $A$ the normalized target is $\sum_k A_k h_{k,l}/\sum_k A_k$. For each of its orbits $O$, the checker verifies

$$\sum_{s\in O}\left(16\sum_k A_k h_{k,l}(s)-\sum_R\lambda_R R(s)\right)\ge0,\qquad\lambda_R>0.$$

For $l=0$ the 18 orbits use site permutations and the pointwise line stabilizer $(x,y)\mapsto(x+ey,dy)$ on physical labels. For $l=1$ site permutations alone give 55 orbits. The transformations fix each target eigenvalue and take separable residual states to separable states. We may average the distribution over the group. Multiplying each orbit inequality by its probability per label and summing now gives the required sign at that vertex.

| Charge line | Certified vertices | Images used | Edges enclosing the disk |
|---|---:|---|---:|
| Through zero | 11 | exchange of the two nonzero charges | 22 |
| Away from zero | 4 | every permutation of the three charges | 24 |

For the second kind the integer triples are $(3,0,4),(9,2,20),(39,24,125),(100,24,26)$ in their respective coordinate orders. The checkers compute both convex hulls over the rationals. In coordinates $(p_0,p_1)$, let a counterclockwise edge run from $a$ to $a+(d_x,d_y)$ and let $g=\det((d_x,d_y),(1/3,1/3)-a)$. The support of the radius-$1/\sqrt6$ disk in its plane gives precisely the inward conditions $g\ge0$ and $9g^2\ge d_x^2+d_xd_y+d_y^2$. Both hold on every edge. Linearity in $p$ proves nonnegativity on the entire disk and hence on all twelve lines. The nine-charge conclusion follows by the twelve-line theorem.

One consequence concerns physical tests with at most four occupied collective charges. The [support factorization](charge-support.md) shows that the case of a line plus one point forces a rank-two logical factor and a residual dyad. This theorem settles that entire case. Thus every negative test with at most four active charges would have exactly three, on one line, with a coefficient matrix outside the stated tensor family. The remaining possibilities there include a matched single block of residual rank two and two occupied blocks carrying different residual dyads.

## Exact replay

Run these commands from the repository root. The first two programs use integer and rational arithmetic to verify every orbit inequality and the two disk inclusions. The third rebuilds the complex partial-transpose contraction from its matrix entries for all 52 distinct off-axis rays and all 729 Bell labels. Lean verifies the triangle-to-disk implication. The twelve-line theorem and the separability arguments are mathematical inputs to these arithmetic checks.

```sh
python3 checks/four-copy-werner/charge-polygons/verify_line_polygon.py
python3 checks/four-copy-werner/charge-polygons/verify_off_axis.py
python3 checks/four-copy-werner/charge-polygons/check_complex_off_axis.py
```

[Axial certificate](../../checks/four-copy-werner/charge-polygons/axial_polygon.json) · [Off-axis certificate](../../checks/four-copy-werner/charge-polygons/off_axis_polygon.json) · [Lean disk lemma](../../proofs/four-copy-werner/ChargeDisk.lean)
