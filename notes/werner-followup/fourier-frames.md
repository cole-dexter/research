# Eighteen-dimensional support spaces in the matched four-qutrit parity check

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Let $H=\{x\in\mathbf F_3^4:\sum_i x_i=0\}$. Use its 27 words as the computational basis of one laboratory's parity-code subspace. The dot product on $H$ is nondegenerate because its orthogonal complement in $\mathbf F_3^4$ is spanned by $(1,1,1,1)$, whose coordinate sum is nonzero. Put $\chi_a(x)=\exp(2\pi i\,a\cdot x/3)$. For $S\subseteq H$ and arbitrary complex numbers $|\eta_x|=1$, define
$$
E_{\eta,S}=\operatorname{span}\{x\mapsto \eta_x\chi_a(x)/\sqrt{27}:a\in S\}.
$$
Each of the 27 phases can be chosen independently.

**Theorem.** For either $b=(0,1,1,1)$ or $b=(1,1,-1,-1)$, let $S$ be any two cosets of $\{a\in H:a\cdot b=0\}$. Then $E_{\eta,S}$ has dimension 18. For every matrix $C$ supported on $H\times H$ with range in $E_{\eta,S}$, of **arbitrary rank**, the four-copy qutrit Werner endpoint expectation $q_4(C)$ is nonnegative. A third 18-dimensional family is specified below. These families and their symmetry images are exactly the 129 frequency sets of maximum cardinality for which the conclusion holds for every phase choice. The same conclusion holds for every set $S$ of at most six frequencies. With $\operatorname{rank}C\le2$, the opposite laboratory may use its entire 81-dimensional physical space. Taking adjoints exchanges the two laboratories.

Here $q_4(C)$ is the expectation of $(I-|\Omega\rangle\langle\Omega|/2)^{\otimes4}$ on $\operatorname{vec}(C)$, where $\Omega=\sum_{j=0}^2|jj\rangle$. For matched inputs of Frobenius norm one, the respective lower bounds for arbitrary two-, three-, four- and five-element frequency sets are $2/9$, $1/12$, $1/18$ and $1/36$. The nine frequencies $(a,-a,b,-b)$, $a,b\in\mathbf F_3$, give a further strict bound of $1/3$.

## A matrix on the 27 frequencies

Write $d(x,y)$ for Hamming distance, $g_x=C_{xx}$ and $M_j=\sum_{d(x,y)=j}|C_{xy}|^2$. The ordered-mismatch decomposition for the four physical sites gives the matched formula
$$
16q_4(C)=g^*Kg+4\sum_T\left|\sum_{(x,y)\in T}C_{xy}\right|^2+8M_3+16M_4,
\qquad K_{xy}=(-1)^{d(x,y)} .
$$
Here $T$ fixes the two mismatching coordinates and their ordered letters. Its three entries vary on the two matching coordinates subject to parity. For a rank-at-most-two matrix whose range lies in $H$, the three column syndromes contribute additively, and the two nonmatching syndromes have nonnegative expectations. This gives the theorem's assertion for unrestricted opposite support once the matched bound is proved. [Tomar, §4.2](https://doi.org/10.5281/zenodo.23992370) · [Matched formula and nonmatching syndromes](weight-four.md)

Drop the nonnegative distance-two term and call the resulting form $L(C)$. The character eigenvalues of $K$ are $11,2,8,-4$, up to order. In particular $g^*Kg\ge-4\sum_x|C_{xx}|^2$. Define
$$
h(z)=-4\mathbf 1_{z=0}+8\mathbf 1_{d(z,0)=3}+16\mathbf 1_{d(z,0)=4},\qquad
N=12I+J-6A_3,
$$
where $J$ has every entry one and $(A_3)_{ab}=\mathbf 1_{d(a,b)=3}$. The bound for $L$ is the sum over columns $y$ of $\sum_x h(x-y)|C_{xy}|^2$. The phases $\eta_x$ disappear from the column compression of this diagonal multiplier. Translation by $y$ conjugates its matrix on the selected frequencies by a diagonal unitary. At $y=0$ the compressed entries are $\widehat h(b-a)/27$, using $\widehat h(c)=\sum_z h(z)\chi_c(z)$.

The two distance indicators have the following unnormalized character sums, obtained by summing over the eight weight-three and six weight-four displacements. The last column includes $h(0)=-4$.

| Weight of $c$ | Weight-three sum | Weight-four sum | $\widehat h(c)$ |
|---|---:|---:|---:|
| 0 | 8 | 6 | 156 |
| 2 | 2 | 0 | 12 |
| 3 | $-1$ | $-3$ | $-60$ |
| 4 | $-4$ | 3 | 12 |

Thus $\widehat h(b-a)=12N_{ab}$. The selected characters form an orthonormal frame, so summing the column bounds gives
$$
16q_4(C)\ \ge\ L(C)\ \ge\ \frac{12}{27}\lambda_{\min}(N[S,S])\,\|C\|_F^2 .
$$

The last constant is exact for $L$ at every nonempty $S$. Let $u$ be a lowest unit eigenvector of $N[S,S]$, $f(z)=\sum_{a\in S}u_a\chi_a(z)/\sqrt{27}$ and $\chi_c$ an eigencharacter of $K$ for $-4$. Take
$$
C_{xy}=\eta_x\overline{\eta_y}\,\chi_c(y)\,f(x-y).
$$
Each column lies in $E_{\eta,S}$, its squared moduli are translates of $|f|^2$, and $g_y=\chi_c(y) f(0)$. Both inequalities in the derivation of the bound for $L$ are equalities. The construction allows arbitrary rank.

## Exact bounds and the limit of the estimate

For the two 18-element frequency sets the characteristic polynomials of $N[S,S]$ are
$$
\begin{aligned}
 b=(0,1,1,1)&:\quad X^5(X-18)(X^2-36X+216)^6,\\
 b=(1,1,-1,-1)&:\quad X^4(X-6)^5(X-18)^4(X-24)^4(X-36).
\end{aligned}
$$
Both matrices are positive semidefinite. The two examples also admit a short physical-coordinate proof. Omitting one frequency coset imposes an equal-amplitude linear relation on each triple of words parallel to $b$. In column $y$, the relation on the triple through $y$ bounds $|C_{yy}|^2$ by twice the sum of the other two squared entries. Both lie at distance three or four, so their weights in $L$ pay the diagonal cost $4|C_{yy}|^2$. Translations of the frequencies preserve $N$, so the choice of omitted coset is immaterial. For the nine displayed frequencies all pairwise distances are even and $N[S,S]=12I+J$.

For all sets of size at most six, the verifier enumerates principal minors. Translation lets every nonempty minor include the origin. It checks every required order, since nonnegativity of all principal minors characterizes positive semidefiniteness for a real symmetric matrix. The smallest determinants at orders one through six are $13,144,972,10368,58320,0$. Exactly 32 of the 65,780 origin-containing order-six minors vanish. The same test gives $N[S,S]\succeq 2I$ for $|S|\le4$ and $N[S,S]\succeq I$ for $|S|\le5$. Gershgorin's bound gives $N[S,S]\succeq 8I$ at size two and $N[S,S]\succeq3I$ at size three.

An order-seven principal minor has determinant $-2{,}985{,}984$. To decide whether the omitted squares restore positivity, we compute the full matched form at the admissible phase choice $\eta=1$.

## Full coherent calculation and maximum dimension

Simultaneously translating both word indices preserves the full form and the Fourier range at $\eta=1$. The translation-character sector $r\in H$ consists of matrices
$$
C_{xy}=\chi_r(y) f(x-y),\qquad
f(z)=\frac1{\sqrt{27}}\sum_{a\in S}u_a\chi_a(z).
$$
These sectors span the range-restricted matrix space and are orthogonal for both the Frobenius norm and the physical form. The diagonal has eigenvalue $\lambda_K(r)$ in its quadratic form. At a displacement $z$ of weight two, the fibre translates $y$ by the three multiples of $e_i-e_j$ on the two coordinates where $z$ is zero. Its coherent nonnegative term therefore adds a diagonal multiplier of 12 at $z$ when $r_i=r_j$, and zero otherwise. The multiplier 12 is the original coefficient 4 times the ratio $3^2/3$ between a coherent squared sum and the sum of its three squared entries. The multipliers at weights three and four remain 8 and 16.

Only $r$ of weight two give a negative $\lambda_K(r)$, namely $-4$. For such an $r$, the two weight-two displacements receiving a nonzero multiplier are exactly $r$ and $-r$. Their Fourier update to $N$ has entry $\chi_{b-a}(r)+\overline{\chi_{b-a}(r)}$, equal to 2 if $(b-a)\cdot r=0$ and $-1$ otherwise. Thus there are six matrices to test, one for each pair $\{r,-r\}$. Write
$$
B_r=4I-2A_3+P_r,\qquad (P_r)_{ab}=\mathbf1_{a\cdot r=b\cdot r}.
$$
On this sector $16q_4(C)/\|C\|_F^2=(36/27)\,u^*B_r[S,S]u/\|u\|^2$. For every other $r$ each physical multiplier is nonnegative. Consequently the matched compression at $\eta=1$ is positive semidefinite exactly when all six principal submatrices are.

The verifier groups the omitted frequency sets under translations, coordinate permutations and common negation. These operations preserve $N$ and permute the six tests. At size 19 the 657,800 eight-word complements containing the origin give 1,984 orbits. Every one fails at least one test. Every larger set contains such a subset. At size 18 there are 4,023 orbits of nine-word complements, and precisely three pass. Each representative also has $N[S,S]\succeq0$, so all three work for **every** phase choice. The following table lists their complements, each up to the stated symmetries.

| Omitted set of frequencies $a\in H$ | Number of distinct 18-element supports |
|---|---:|
| $a_1=0$ | 12 |
| $a\cdot(1,1,-1,-1)=0$ | 9 |
| $(a_1,a_2)\in\{(0,0),(0,1),(1,0)\}$ | 108 |

The uniform six-mode theorem also reaches a physical limit. In lexicographic order on the ternary words of $H$, numbered from zero, choose $S=(0,1,2,12,13,24,25)$, $r=(0,0,1,2)$ and $u=(2,2,1,2,2,2,2)$. Then $u^*B_r[S,S]u=-3$ and $\|u\|^2=25$. The corresponding normalized physical expectation is $-1/100$. This matrix has rank seven because the convolution by $f$ has seven nonzero Fourier eigenvalues and multiplying its columns by $\chi_r$ preserves rank. The verifier also reconstructs its 16 physical partial traces directly in Eisenstein integers. The maximum-dimension calculation concerns all-rank positivity and leaves the full matched endpoint for Schmidt rank two open.

## Replay

Run the following from the repository root using Python 3 and its standard library. It checks the Fourier table, both characteristic polynomials, the exact orbit and principal-minor computations, and the physical rank-seven example. [Exact verifier](../../checks/four-copy-werner/fourier-frames/verify.py)

```sh
python3 -BO checks/four-copy-werner/fourier-frames/verify.py
```
