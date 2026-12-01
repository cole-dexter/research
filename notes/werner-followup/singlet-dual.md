# The sharp Werner dual bound for globally SU(3)-invariant matrices

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

The maximum of the four-copy dual ratio on all globally $SU(3)$-invariant matrices in its domain is exactly $7/8$. The singlet construction below identifies the representation attaining the maximum and gives a smaller four-parameter family with sharp ratio $17/21$.

Let the local physical dimension be three. Identify a four-site matrix with its vectorization across Alice and Bob, using the Hilbert–Schmidt inner product. Write $P_i$ for the normalized maximally entangled projector on Alice and Bob's $i$th pair. On vectorized matrices $P_i$ replaces a site's matrix by its trace times $I/3$. Put $H_i=I-3P_i/2$, $M=H_1H_2H_3H_4$ and $B=I-M$. The space $K_4=\operatorname{ran}B$ is spanned by matrices with an identity in at least one tensor factor. For nonzero $Y\in K_4$ the dual score is

$$
R(Y)=\frac{s_1(Y)^2+s_2(Y)^2}{\langle Y,B^+Y\rangle}.
$$

Here $B^+$ is the Moore–Penrose inverse and $s_i$ are the decreasing singular values. The four-copy endpoint test seeks a score greater than one. The family below has a strict gap even though it contains a small-rank matrix with entangled support on both sides.

## Four embeddings

Write $\varepsilon=\sum_{\pi\in S_3}\operatorname{sgn}(\pi)|\pi(0)\pi(1)\pi(2)\rangle$. For $1\le i\le4$, let $U_i v$ place $v$ at site $i$ and $(-1)^{i-1}\varepsilon$ on the other three sites in increasing order. Put

$$
A_i=U_iU_i^*,\qquad Y(c)=\sum_{i=1}^4 c_i A_i,\qquad c_i\in\mathbb C.
$$

Each $A_i$ is a singlet outer product times $I_i$, so $Y(c)\in K_4$. The diagonal Gram blocks are $6I_3$, and the off-diagonal blocks are $-2I_3$. Indeed in a distinct-site contraction the shared two symbols must be the complement of the inserted symbol, and their two orders each contribute $-1$. The four maps sum to zero, in agreement with $\bigwedge^4\mathbb C^3=0$.

Set $E=\mathbf1^\perp\subset\mathbb C^4$, $P=I-\mathbf1\mathbf1^*/4$, and $D_c=\operatorname{diag}(c)$. The combined map from $\mathbb C^4\otimes\mathbb C^3$ with blocks $U_i$ has Gram matrix $8P\otimes I_3$. After discarding its nullspace its polar factor is an isometry. Hence $Y(c)$ is unitarily equivalent to $8(PD_cP)|_E\otimes I_3$ on a nine-dimensional subspace, and is zero on its orthogonal complement. This holds for complex $c$, including non-Hermitian $Y(c)$.

## Bell masses

Let $p_j$ denote the squared Hilbert–Schmidt norm in the joint subspace with exactly $j$ Bell hits. Write $s=\sum|c_i|^2$ and $t=\sum c_i$. Then

$$
(p_0,p_1,p_2,p_3,p_4)=(0,80s,16s+8|t|^2,0,4|t|^2).
$$

For any matrix $D$ on $n$ sites, commuting local projectors give

$$
m_k=\sum_{|S|=k}3^{-k}\|\operatorname{Tr}_S D\|_F^2
     =\sum_{j=k}^n {j\choose k}p_j(D).
$$

For $D=|\varepsilon\rangle\langle\varepsilon|$, the trace is six. The one- and two-site reduced density matrices of $D/6$ each have three nonzero eigenvalues $1/3$. The four moments are $36,12,4,4/3$, giving masses $80/3,8,0,4/3$. Adding a local identity increases the hit number by one and multiplies every mass by three. Thus a single $A_i$ has masses $0,80,24,0,4$. The one-hit components of distinct $A_i$ lie in mutually orthogonal sectors, since the one hit must occur at $i$. The four-hit mass is $|\operatorname{Tr}Y|^2/81=4|t|^2$. Finally $\|Y\|_F^2=96s+12|t|^2$, from the Gram blocks above, giving $p_2$ by subtraction. Since $B$ has eigenvalue $1-(-1/2)^j$ on the $j$-hit sector, it follows that

$$
\langle Y,B^+Y\rangle=\frac{224}{15}(5s+|t|^2).
$$

## Exact maximum over all complex coefficients

The sharp value is $17/21$, attained at $c=(23,-1,-1,-1)$. In fact

$$
R(Y(c))=\frac{60}{7}\frac{\|PD_cP\|_{\rm op}^2}{5s+|t|^2}.
$$

The operator norm is $\max_{x,y}|\sum\bar x_i y_i c_i|$ over unit vectors $x,y\in E$. The coefficient metric $5I+\mathbf1\mathbf1^*$ has inverse $\tfrac15(I-\mathbf1\mathbf1^*/9)$. Maximizing over $c$ by Cauchy–Schwarz therefore gives

$$
\sup_{c\ne0}R(Y(c))=\tfrac{12}{7}\max_{x,y\in E,\ \|x\|=\|y\|=1}
\left(\sum_i|x_i|^2|y_i|^2-\tfrac19|\langle x,y\rangle|^2\right).
$$

Write $x=T X,\ y=T Y$, where $T$ has columns forming an orthonormal basis of $E$ and its four rows are $(1,1,1)/2,\ (1,-1,-1)/2,\ (-1,1,-1)/2,\ (-1,-1,1)/2$. For $Z=X,Y$, write $R^Z_{ab}+iI^Z_{ab}=\bar Z_a Z_b$ and $z_a=|X_aY_a|$. Expanding the last display's parenthesis yields

$$
\tfrac14+\sum_{a<b}\big(\tfrac79R^X_{ab}R^Y_{ab}-\tfrac29 I^X_{ab}I^Y_{ab}\big)-\tfrac19\sum_a z_a^2.
$$

The real diagonal matrix with entries $7,-2$ has operator norm seven, so each summand in parentheses is at most $7z_a z_b/9$. With $S=\sum_a z_a\le1$ and $\sum z_a^2\ge S^2/3$, the whole expression is at most

$$
\tfrac14+\tfrac7{18}S^2-\tfrac12\sum z_a^2
\le \tfrac14+\tfrac29 S^2\le\tfrac{17}{36}.
$$

Equalities hold at $X=Y=(1,1,1)/\sqrt3$, for which $x=y=(3,-1,-1,-1)/(2\sqrt3)$. The optimizing coefficient direction is $c=(23,-1,-1,-1)$. Equivalently $PD_cP|_E=24(Pe_1)(Pe_1)^*-I_E$ has eigenvalues $17,-1,-1$, giving $R=17/21$ directly.

## A primitive rank-six member

For $c=(1,1,-1,-1)$, the physical matrix has eigenvalues $+8,-8$, each of multiplicity three, and 75 zero eigenvalues. Its Bell masses are $0,320,64,0,0$, hence its score is $128/(896/3)=3/7$. Its range and co-range coincide and have no fixed pure factor on any proper subset of physical sites. Indeed the ranks of every one-, two- and three-site reduction of the range projector $Y^2/64$ are $3,9,17$, respectively. A fixed pure factor on a subset would force that subset's reduced projector to have rank one. Its operator Schmidt ranks across the four singleton cuts are all 9. Across $12|34,13|24,14|23$ they are $18,16,16$.

## A symmetry obstruction

More generally, suppose $YY^*$ commutes with both $X^{\otimes4}$ and $Z^{\otimes4}$, for the qutrit shift and phase generators $X,Z$. The projective commutator is a primitive cube root because $4\equiv1\bmod3$. In every positive eigenspace of $YY^*$, $X^{\otimes4}$ cycles the three eigenspaces of $Z^{\otimes4}$. All positive singular-value multiplicities are consequently divisible by three, giving $s_1^2+s_2^2\le2\|Y\|_F^2/3$. For $Y\in K_4$, the minimum positive eigenvalue of $B^+$ is $2/3$, so this one-sided symmetry excludes a score greater than one. It applies in particular to global $SU(3)$-invariant matrices in $K_4$. The sharper $17/21$ uses the singlet family's Bell masses.

## The sharp bound for the entire globally invariant sector

Suppose $Y$ commutes with $g^{\otimes4}$ for every $g\in SU(3)$. Among all nonzero such $Y$ in $K_4$, the exact maximum of the dual score is $7/8$. One maximizing matrix is $Y=B(A_1/6)$, with $B$ acting on the vectorized matrix.

By Schur–Weyl duality the four irreducible $SU(3)$ representations in $(\mathbb C^3)^{\otimes4}$ have Young shapes $[4],[31],[22],[211]$, dimensions $15,15,6,3$ and multiplicities $1,3,2,3$. The two dimension-15 representations have distinct highest weights. Each invariant matrix acts on a multiplicity space tensored with identity on its irreducible space. If a top singular value comes from a block of dimension at least six, its multiplicity is at least six. The bound $B^+\ge(2/3)I$ on $K_4$ then gives $R(Y)\le1/2$.

It suffices to compute the maximum from the three-dimensional irreducible representation. The signed maps $U_i$ are intertwiners for the defining representation, since the three-site determinant singlet is $SU(3)$-invariant. Their combined image has dimension nine, exhausting this isotypic component. Let $h_{ia}$ be the four sign rows from the matrix $2T$ above. Set $W_a=\sum_i h_{ia}U_i/\sqrt{32}$ and $D_{ab}=W_aW_b^*$, for $1\le a,b\le3$. The Gram identity gives $W_a^*W_b=\delta_{ab}I_3$. For unit $x,y\in\mathbb C^3$, put $D(x,y)=\sum_{a,b}x_a\bar y_b D_{ab}$. Its physical inner product against any invariant $Y$ equals three times the corresponding matrix element in the multiplicity space. For each $D=D(x,y)$ the weighted duality identity gives

$$
\sup_{0\ne Y\in K_4,\ {\rm invariant}}
 \frac{|\langle D,Y\rangle|^2}{\langle Y,B^+Y\rangle}
 =\langle D,BD\rangle.
$$

This is Cauchy–Schwarz after inserting $(B^+)^{1/2}$ and $B^{1/2}$. Equality is attained at $Y=BD$ whenever the right side is positive. The operator $B$ preserves global invariance, so this optimizer belongs to the prescribed sector. The maximum contribution to $R$ from this irreducible block is therefore $(2/9)\max_{x,y}\langle D(x,y),B D(x,y)\rangle$.

In the stated real basis the physical contractions are

$$
16\langle D_{ab},B D_{cd}\rangle
 =39\delta_{ac}\delta_{bd}+18\delta_{ab}\delta_{cd}
 +27\delta_{ad}\delta_{bc}-63\,\mathbf1_{a=b=c=d}.
$$

This finite identity can be obtained directly by expanding $B$. In detail, attach the signed singlet entries from the definition of $U_i$, form $D_{ab}$, and sum
$-\sum_{S\ne\varnothing}(-1/2)^{|S|}\langle\operatorname{Tr}_S D_{ab},\operatorname{Tr}_S D_{cd}\rangle$.
Thus the four nonzero entry types in the table for $16\langle D_{ab},BD_{cd}\rangle$ are $21$ for $aa,aa$, $39$ for $ab,ab$, $18$ for $aa,bb$ and $27$ for $ab,ba$, where $a\ne b$ in the last three. The checker evaluates all 81 entries over the rationals.

Contraction with $x,y$ gives

$$
16\langle D(x,y),BD(x,y)\rangle
 =39-63\sum_a |x_a y_a|^2+18|x^*y|^2+27|x^{\mathsf T}y|^2 .
$$

Set $S=\sum_a|x_a y_a|\le1$. Each overlap is at most $S$, and $\sum|x_a y_a|^2\ge S^2/3$. The right side is bounded by $39+24S^2\le63$, with equality at $x=y=(1,1,1)/\sqrt3$. There $D=A_1/6$, proving both attainment and the claimed value $(2/9)(63/16)=7/8$. This conclusion permits arbitrary complex globally invariant $Y$, including operators coupling the multiplicity coordinates. The one-sided Weyl commutant condition in the preceding section is weaker and has only the stated upper bound one here.

## Reproduction and context

Run `python3 checks/four-copy-werner/dual-rank/singlet.py` from the repository root with Python 3.10 or later. The [companion checker](../../checks/four-copy-werner/dual-rank/singlet.py) uses sparse integer matrices and rational row elimination from the Python standard library. It checks the Gram blocks, a full polarization basis for the Bell masses, the stated finite ranks and spectra, the score at the maximizing coefficient vector, and all 81 physical entries for the global invariant optimum.

The three-qutrit antisymmetric singlet is a standard determinant state. Cabello gives its general $N$-particle construction. Johnston and Kribs develop Schmidt norms and their relation to Werner-state distillability. These sources provide background for the construction and norm test. [Cabello, Phys. Rev. Lett. 89, 100402 (2002)](https://doi.org/10.1103/PhysRevLett.89.100402) · [Johnston and Kribs, A Family of Norms with Applications in Quantum Information Theory](https://arxiv.org/abs/0909.3907).

The equality conditions also determine the optimizers in the globally invariant problem. Equality in both triangle inequalities for the inner products forces $x,y$ to be the same real sign vector up to independent phases, with all three moduli $1/\sqrt3$. The four such projective lines are the four rows of the real tetrahedral frame. Equality in weighted Cauchy–Schwarz gives precisely the four projective choices $Y=B(A_i)$. In the normalization $Y=B(A_1/6)$ its eigenvalues are $21/16$ three times, $1/16$ thirty times and $-1/16$ forty-eight times. Indeed the factor on the last three sites of $B(A_1/6)$ equals $|\varepsilon\rangle\langle\varepsilon|/4+(F_{12}+F_{13}+F_{23})/24-I/16$, where the swaps act among those three sites. The swap sum acts by $-3,3,0$ on their alternating, symmetric and mixed-symmetry sectors, respectively. The dual numerator is $441/128$ and its denominator is $63/16$.
