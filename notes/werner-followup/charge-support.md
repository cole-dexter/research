# A necessary affine line in the collective charge support

Cole Dexter and GPT 6.2 Astra · [Four-copy Werner investigation](../four-copy-werner.md)

Use the logical coordinates $\mathbb C^3\otimes\mathbb C^{27}$ for four physical qutrits. Write
$$
 C=\sum_{\chi\in A}W_\chi\otimes S_\chi,
 \qquad A=\{\chi:S_\chi\ne0\}\subset\mathbb F_3^2.
$$
Take $W_{(u,v)}=X^uZ^v$, so that $\det W_\chi=1$ and $\|W_\chi\|_F^2=3$. The change to logical coordinates preserves matrix rank. The endpoint observable preserves the nine collective charges, so their contributions to the quadratic form $q_4$ add without interference.

**Theorem.** If $C\ne0$ has rank at most two and $A$ contains no affine line, then $q_4(C)\ge0$. Equality requires $A=\{\chi,-\chi\}$ with $\chi\ne0$. Quantitatively, put $p_\chi=3\|S_\chi\|_F^2/\|C\|_F^2$ and let $m$ be the largest $p_\chi+p_{-\chi}$ over nonzero opposite pairs contained in $A$, taking $m=0$ if there are none. The normalized energy is at least $(1-m)/24$, improved to $(1-m)/16$ when $0\notin A$. Consequently a negative physical test must contain an entire affine line of active charges in every choice of local Weyl frame obtained by simultaneous changes of basis at each physical site. This necessary condition includes lines disjoint from the origin.

We use the certified [two-charge bounds](charge-pairs.md). For distinct $u,v$ and any rank-one residual matrix $S$, the average of the residual expectations on charges $u,v$, normalized by $\|S\|_F^2$, is at least $m_{uv}$. The value is $1/24$ if one charge is zero, $0$ for a nonzero opposite pair, and $1/16$ for linearly independent charges. These are all the cases over $\mathbb F_3$. The certificate holds for every PPT residual state, in particular for the product vector obtained by vectorizing $S$.

## The determinant and the residual matrices

A subset of the affine plane with no three collinear has at most four points. Indeed, among five points there would be ten unordered pairs, but at most two pairs parallel to each of the four directions. For any such line-free set $A$, conjugation by $X$ and by $Z$ leaves the determinant unchanged and acts on the Weyl coordinates by characters. Thus every surviving cubic monomial in the determinant has total charge zero. A monomial with a repeated index must then have three equal indices, and three distinct indices of sum zero form an affine line. The pure coefficients are $\det W_\chi=1$, giving the polynomial identity
$$
 \det\!\left(\sum_{\chi\in A}z_\chi W_\chi\right)=\sum_{\chi\in A}z_\chi^3 .
$$
Every nonzero singular member of this matrix space has rank exactly two. At a matrix of rank at most one all first derivatives of its determinant vanish, whereas the coordinate derivatives here are $3z_\chi^2$.

For an arbitrary residual covector $x$ and residual vector $y$, set $f_\chi(x,y)=xS_\chi y$. The compression $\sum_\chi f_\chi(x,y)W_\chi$ has rank at most two, hence $\sum_\chi f_\chi(x,y)^3=0$ identically. For generic $y$, all the forms $f_\chi(\cdot,y)$ are nonzero. Up to four pairwise nonproportional linear forms have linearly independent cubes over $\mathbb C$. To see this, restrict them to a generic two-dimensional subspace on which all their projective directions remain distinct, choose coordinates avoiding infinity, and apply the Vandermonde determinant to their binary cubic coefficients.

Suppose the projective vector $[f_\chi(x,y)]_\chi$ varies with $x$ for generic $y$. The cubes cancel within each proportionality class of forms at that $y$. Each class therefore has at least two indices and there are at least two classes. There must be exactly four active indices, split into two pairs. Within each pair the two forms have a constant ratio whose cube is $-1$. There are finitely many pairings and ratios. For each choice, its two form identities are linear closed conditions on $y$. The union covers a dense open subset of the irreducible residual vector space, so a single choice holds for every $y$. It follows, after relabelling, that
$$
 C=L_1\otimes S+L_2\otimes T,\qquad
 L_1=W_a+\alpha W_b,\quad L_2=W_c+\beta W_d,\quad \alpha^3=\beta^3=-1 .
$$
The same reasoning applies with $x,y$ exchanged if the projective vector varies with $y$ for generic $x$.

Every $L_1+\lambda L_2$ has rank two, by the determinant identity and its gradient. If $S$ had rank at least two, compress the residual space to an invertible $2\times2$ minor of $S$. Independent invertible changes at the two ends send that minor to the identity. Apply a similarity to triangularize the compressed $T$ while retaining the identity. The resulting block triangular compression of $C$ has diagonal blocks $L_1+\lambda_1 L_2,L_1+\lambda_2 L_2$, both of rank two. It has rank at least four, contradicting the assumed rank of $C$. Interchanging the pairs gives $\operatorname{rank}S=\operatorname{rank}T=1$.

If neither variable gives projective variation generically, fix a generic $x_0$. For generic $(x,y)$ the nonzero vector $f(x,y)$ is proportional to $f(x_0,y)$, which is proportional to a single fixed vector by the condition in $y$. All resulting linear relations extend to every $(x,y)$ by polynomial identity. Thus $C=L\otimes S$, where $L=\sum c_\chi W_\chi$ is singular of rank two and $S$ has rank one.

## Sign and equality

In the two-pair case both contributions have equal squared amplitudes within each pair. Orthogonality of charges gives
$$
 q_4(C)\ge 6\|S\|_F^2m_{ab}+6\|T\|_F^2m_{cd},\qquad
 \|C\|_F^2=6(\|S\|_F^2+\|T\|_F^2).
$$
At least one of these two pair bounds is strictly positive. Otherwise both pairs are opposite, in different directions. Each $L_i$ is then a normal rank-two linear combination of powers of a single Weyl (up to scalar phases). Its kernel and its adjoint kernel coincide and are an eigenline of that Weyl. Weyls in different directions commute up to a nontrivial cube root of unity and cannot share an eigenline. This makes both the right kernels and the left kernels of $L_1,L_2$ different. Write $S=uv^*$ and $T=st^*$. The residual matrices are independent in the varying case. If both $u,s$ and $v,t$ are independent, independent residual coordinate changes put $C$ into a direct sum with blocks $L_1,L_2$, of rank four. If only the left vectors are proportional, the image has dimension $\dim(\operatorname{im}L_1+\operatorname{im}L_2)=3$. If only the right vectors are proportional, apply the same argument to $C^*$. All three cases contradict the rank bound.

In the tensor case put $p_\chi=|c_\chi|^2/\sum|c_\chi|^2$. The Fermat identity gives
$$
 |c_i|^3\le\sum_{j\ne i}|c_j|^3
 \le\left(\sum_{j\ne i}|c_j|^2\right)^{3/2},
$$
so all $p_i\le1/2$. The probability vectors subject to this cap form the convex hull of uniform distributions on distinct pairs. Indeed a vertex cannot have two coordinates strictly between $0$ and $1/2$, since they can be perturbed in opposite directions. The sum condition then forces exactly two coordinates equal to $1/2$. Apply the pair bounds to this convex combination with the same normalized residual product for every pair. If a pair representation uses two opposite-pair edges $\{a,-a\}$ and $\{b,-b\}$ with positive weights, remove the smaller weight from each and add that same weight to each of $\{a,b\},\{-a,-b\}$. This preserves every charge probability and leaves at most one opposite edge with positive weight, since $|A|\le4$. Its weight is at most the mass of its two endpoints, hence at most $m$. The same bound holds for the opposite edge, if present, in the two-pair matrix decomposition above. All other pairs have certified margin at least $1/24$, or $1/16$ when the zero charge is absent. The quantitative bounds follow. For active support of size at least three, $m<1$ and the energy is strictly positive. Nonzero single-charge support is impossible by the determinant identity. Thus every nonzero line-free zero must be supported on one opposite pair.

The choice of ordinary determinant-one Weyl representatives fixes the harmless phases in the cubic identity. Simultaneous physical changes of basis in the operator picture conjugate $C$ by a product unitary. They preserve its rank and energy, so the support obstruction applies afresh in each such frame. The proof does not establish the sign for supports containing a line.

## Four charges consisting of one line and one point outside it

Suppose all four coefficient matrices are nonzero and the support has this shape. Then $C=L\otimes S$ with a rank-two logical $L$ and a rank-one residual $S$. To see this, left multiply the logical matrices by the inverse Weyl at a point of the line. This step preserves rank and is used only to analyze the determinant. The line becomes a commuting triple proportional to $I,U,U^2$ with $U$ a nonidentity Weyl. In the eigenbasis of $U$ the three coefficients give diagonal entries $l_0,l_1,l_2$, invertible linear combinations of those coefficients. The fourth Weyl cyclically permutes the three eigenspaces and may carry phases. Its scalar coefficient $b$ therefore gives the determinant $l_0l_1l_2+\gamma b^3$ with $\gamma\ne0$.

Apply this formula to all residual contractions. At generic fixed $y$, $b(\cdot,y)$ is a nonzero linear form. Since $l_0l_1l_2=-\gamma b^3$, unique factorization shows that all three $l_i(\cdot,y)$ are proportional to that form. The same argument applies at a generic fixed $x$. The projective coefficient vector is constant by the independent-parameter argument above. This gives the tensor factorization. The logical matrix is singular and its cofactor from any two diagonal positions is nonzero, since $b\ne0$ implies each $l_i\ne0$. Hence it has rank two and the residual has rank one.

In particular, a negative physical test supported on at most four collective charges would imply a negative test supported on just three collinear charges. The line-free case is excluded above. In the four-charge case just factored, the Bell probability vector of the logical rank-two matrix is a convex combination of probabilities of rank-at-most-two matrices supported on single affine lines. This is the dual cone statement of the twelve-line theorem, or follows from its constructive decomposition. Every probability outside the original support vanishes in every term of this convex combination. Distinct lines meet this four-point set in at most two points, apart from the original line. Two-point contributions have nonnegative energy by the pair certificates, so a negative average needs a negative term on that original line. This reduction concerns supports of size at most four. The [full logical-factor theorem](collective-product.md) now proves nonnegativity for the line-plus-one case, as well as for every logical matrix with a shared residual dyad. A potential negative on at most four charges must have exactly three collinear charges and lie outside that tensor family. [Twelve-line theorem and decomposition](../../papers/qutrit-bell-schmidt-number.md)

The exact determinant expansion reproduces the nine cubes and twelve affine-line monomials and checks every line-free support. Lean checks the determinant of the complex $3\times3$ Weyl matrix with arbitrary coefficients, its reduction to the sum of cubes on line-free supports, and the squared-modulus bound when matrix rank is at most two. The tensor factorization and the use of the pair certificates are written arguments. [Polynomial replay](../../checks/four-copy-werner/dual-rank/cap_determinants.py) · [Lean matrix proof](../../proofs/four-copy-werner/WeylCap.lean) · [Power-sum lemma](../../proofs/four-copy-werner/ChargeBalance.lean)

The [five-charge classification](five-charges.md) identifies the two possible support patterns and gives the rank-two normal form on two crossing lines when both residual support dimensions exceed one.
