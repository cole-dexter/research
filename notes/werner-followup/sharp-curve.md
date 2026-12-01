# An exact minimum for four qutrit Werner copies below the endpoint

Cole Dexter and GPT 6.2 Astra · [Four-copy investigation](../four-copy-werner.md)

Let $C$ range over all complex matrices on $(\mathbb C^3)^{\otimes4}$ with $\operatorname{rank} C\le2$ and $\|C\|_F=1$. Under vectorization the rank is the Schmidt rank across the two laboratories. Put $\Omega=\sum_{i=0}^2|ii\rangle$ and let $q_t(C)$ be the expectation of $(I-t|\Omega\rangle\langle\Omega|)^{\otimes4}$ on $\operatorname{vec} C$.

**Theorem.** For every $0\le t\le 487/1000$,
$$
\min_C q_t(C)=(1-2t)(1-t)^3=:m(t).
$$
For $0<t\le487/1000$, the minimizers are precisely the local-unitary and site-permutation images of $(P_2/\sqrt2)\otimes (|0\rangle\langle0|)^{\otimes3}$ up to overall phase. Here $P_2$ is a rank-two orthogonal projector on one qutrit. At $t=0$ every unit matrix in the domain attains the minimum.

The interval includes states with negative partial transpose, which here starts at $t>1/3$. For a normalized Werner state $\rho_t=(I-tF)/(9-3t)$ with swap $F$, the physical minimum of $(\rho_t^\Gamma)^{\otimes4}$ is $m(t)/(9-3t)^4$. Mishra and Senthilkumar give the product candidate and report numerical evidence for four copies. Tomar proves a positive lower bound farther along the parameter range. The exact value of the unrestricted minimum at $t=1/2$ is still unknown. [Mishra and Senthilkumar, support notes §8](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L1146-L1157) · [Tomar, four-copy certificate](https://doi.org/10.5281/zenodo.23992387) · [Previously established positivity interval](../four-copy-werner-margin.md)

On 10 November 2026, Yancun Yan gave the grouped endpoint identity for every copy count. For four copies, his Corollary 4.4 shows that a fixed rank-at-most-two matrix obeys the sharp lower bound at every parameter through $1/2$ exactly when it obeys the endpoint inequality. His Theorem 6.5 identifies the product-core equality cases under nonnegativity of all grouped endpoints. Here the certificate at $t=0.49$ and the quantitative estimates near product cores prove the stated minimum and classification for every admissible four-qutrit matrix through $t=0.487$, without assuming the unrestricted four-copy endpoint. [Yan, Theorems 1.1 and 6.5 and Corollary 4.4](https://doi.org/10.5281/zenodo.24114803)

## Comparing different parameters on the same matrix

For a polynomial of degree at most four, define a linear functional $L_C$ by
$$
L_C(x^j)=\binom4j^{-1}\sum_{|J|=j}\|\operatorname{Tr}_J C\|_F^2.
$$
Thus $L_C(1)=1$ and $q_t(C)=L_C((1-tx)^4)$. For a partition shape $\pi$ of four write $Q_\pi(C)=L_C(\prod_{j\in\pi}(1-x^j/2))$. This averages the endpoint expectation over ways to group the sites into blocks of sizes $\pi$. Indeed, averaging any monomial of degree $k$ averages the partial traces over all subsets of size $k$ by permutation symmetry. In particular $Q_{1111}=q_{1/2}$ and $Q_4=1-|\operatorname{Tr}C|^2/2$. The last expression is nonnegative by the rank bound. The two-copy and three-copy theorems imply $Q_{22},Q_{211}\ge0$. For unequal block dimensions, embed each block in the largest local dimension by padding with zero entries. This preserves the matrix rank and the partial-trace norms. [Fraser, Huber, Pozsgay and Vona, two-copy theorem](https://arxiv.org/abs/2607.24309) · [Tomar, three-copy dimension-uniform endpoint](https://doi.org/10.5281/zenodo.23992387) · [MacCormack and Bao, three-copy sharp minimum and partition comparison](https://github.com/physical-superintelligence/oqp-batch-2026/blob/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner/paper/oqp02-three-copy-werner.pdf)

Yan's Remark 3.3 gives the following four coefficients. It assigns one weight to each partition. Passing to our averages multiplies the weights of shapes $211$ and $22$ by six and three, respectively. His Corollary 4.4 also proves that the weights on $1111$ and $4$ simultaneously attain their largest possible values. [Yan, Remark 3.3 and Corollary 4.4](https://zenodo.org/records/24114803/files/Yan_Grouped_endpoint_forms_Werner_preprint.pdf#page=9)

Expanding the polynomials gives
$$
D_t:=q_t(C)-m(t)=a(t)q_{1/2}(C)+b(t)Q_{211}(C)+c(t)Q_{22}(C)+e(t)Q_4(C),
$$
where
$$
\begin{aligned}
a(t)&=4t(1+2t^2)/3,& b(t)&=4t(1-2t)(1+2t)/3,\\
c(t)&=t(1-2t)(5-8t)/3,& e(t)&=t(1-t)(1-2t)(2-3t)/3.
\end{aligned}
$$
On $0<t\le1/2$, $a$ is positive and the ratios $b/a,c/a,e/a$ decrease strictly. Their common denominator can be written $4(1+2t^2)$, with respective numerators $4(1-4t^2)$, $(1-2t)(5-8t)$ and $(1-t)(1-2t)(2-3t)$. Every numerator is nonnegative and strictly decreasing. For $0<t<u\le1/2$ set $\alpha=a(t)/a(u)$ and $\mu_j=j(t)-\alpha j(u)$ for $j=b,c,e$. Subtracting $\alpha D_u$ gives the exact identity
$$
D_t=\alpha D_u+\mu_b Q_{211}+\mu_c Q_{22}+\mu_e Q_4,\qquad \mu_b,\mu_c,\mu_e>0.
$$

## From a certified lower bound to the exact minimum

Use $u=49/100$. In the proof of Tomar’s Lemma 3.6, positive semidefinite block terms, exact equality constraints and a uniformly bounded residual give $q_u\ge \nu-\mathrm{cost}$ under the author’s normalization $\|C\|_F^2=1/2$. The archive gives
$$
\nu=\frac{51316621966858282389173}{38685626227668133590597632},\qquad \mathrm{cost}<\frac{3904771}{10^{15}}.
$$
Homogeneity doubles this lower bound at unit norm. Thus $D_u\ge-\epsilon_0$ with $\epsilon_0=2064/10^{11}$. This step uses a rigorous residual bound for every physical input. The following argument identifies the minimizer despite the finite slack in that certificate. [Original verification archive, Lemma 3.6 and §3.1](https://doi.org/10.5281/zenodo.23992387)

Set $t=487/1000$ and suppose $D_t\le0$. Let $d=Q_4(C)$ and $R=\alpha\epsilon_0$. The comparison and positivity give $\mu_c Q_{22}(C)+\mu_e d\le R$. After a phase change take $\operatorname{Tr} C\ge0$, choose a two-dimensional plane containing its range with projector $\Pi$, and put $P=\Pi/\sqrt 2$. On the linear space of matrices with range in that plane, $Q_{22}$ is positive semidefinite by the two-copy theorem. Its square root is therefore a seminorm. For $X=C-P$ the exact norm and trace losses give
$$
Q_{22}(X)\le \|X\|_F^2+\tfrac14|\operatorname{Tr} X|^2
=2(1-\sqrt{1-d})+\tfrac12(1-\sqrt{1-d})^2\le1.001 d .
$$
The last bound holds for $d\le10^{-4}$ by writing $1-\sqrt{1-d}=d/(1+\sqrt{1-d})$ and using $\sqrt{1-d}\ge0.9999$. The weighted Cauchy–Schwarz inequality for $\sqrt{Q_{22}(P)}\le\sqrt{Q_{22}(C)}+\sqrt{1.001d}$ now gives
$$
d\le R/\mu_e<0.0000698,\qquad
Q_{22}(P)\le R(1/\mu_c+1.001/\mu_e)<0.0000874.
$$
The cut-rigidity estimate then puts $C$ within Frobenius distance $0.0295$ of a normalized product core. It uses two overlapping nearly pure two-site marginals of $\Pi/2$ to select three compatible spectator vectors. The local chart estimate proves $q_{1/2}(C)\ge0$ throughout a radius $0.031$ around this core family. Its proof treats separately the directions of vanishing endpoint curvature, on which the rank-two factorization supplies an exact zero family. [Cut rigidity](product-core-rigidity.md) · [Endpoint neighborhood and uniform radius](uniform-core-neighborhood.md) · [Chart and eigenvalue calculation](core-chart.md)

All four summands of $D_t$ are consequently nonnegative. Equality forces $Q_4(C)=Q_{22}(C)=0$ since $c(t),e(t)>0$. The norm formula then gives $C=P$, and the zero-deficit case of cut rigidity identifies $P$ as a product core. Direct substitution gives $q_t=m(t)$ on every such core. At any $0<s<t$, the comparison $D_s\ge a(s)D_t/a(t)$ transfers the lower bound. Equality at $s$ implies equality at $t$ on the same matrix, proving the full classification. The case $s=0$ follows from the identity operator.

There is an independent check on the use of the endpoint chart. Repeating the displayed bounds at $t=47/100$ gives $d<0.00000913$, $Q_{22}(P)<0.00001145$, and distance less than $0.01065$. The interior chart alone gives $q_t>m(t)$ for all noncore states within radius $0.014$ at that parameter.

## Verification scope

Lean checks the scalar partition comparison and the rational cutoff calculations. The grouped-copy results, the geometry of projections and the rank-two chart are mathematical ingredients of the written proof. The six audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. They replay with `lake env lean -DwarningAsError=true /path/to/SharpCurve.lean` in Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1. The chart checks independently reconstruct the normal quadratic form from the physical tensor map. We reran Tomar’s verifier on the original certificate. All 3,816 semidefinite blocks passed. The 13-prime reconstruction and five equality groups gave 28,621 exact orbit residuals. An independent rational summation of those residuals gives a gap below $2.063500\times10^{-8}$ at $t=0.49$. [Lean arithmetic](../../proofs/four-copy-werner/SharpCurve.lean) · [Chart checks](../../checks/four-copy-werner/core-chart/) · [Certificate audit](../../checks/four-copy-werner/sharp-curve/)

At $t=1/2$ the positive coefficients which forced a hypothetical minimizer into the local region vanish. The theorem leaves open the possibility of a negative witness outside that region.

At $t=0.49$ a separate examination of Tomar’s dual multipliers proves the sharp lower bound for matrices with trace deficit at least 0.01475 or averaged cut deficit of the range projector at least 0.00688. The remaining matrices at this parameter are still untreated. [Exact dual penalties and verification](dual-penalties.md)
