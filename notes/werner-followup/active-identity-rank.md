# A sharp rank bound from one-identity components

Cole Dexter and GPT 6.2 Astra

Let $d\ge3$ and $n\ge1$. On $n$ copies of $\mathbb C^d$, let $L_i$ be the space of matrices with an identity factor at site $i$, and $K_n=\sum_i L_i$. The orthogonal splitting $M_d=\mathbb CI\oplus M_d^0$, where $M_d^0$ consists of traceless matrices, decomposes $K_n$ by the nonempty set of identity positions. Call $i$ *active* for $Y\in K_n$ when its component with identity set exactly $\{i\}$ is nonzero. Let $S$ be the active set and $h=|S|$. The ordinary matrix rank is across the full Alice–Bob partition. The [dual formulation](low-rank-kernel.md#consequences-for-the-unrestricted-four-copy-problem) identifies where these operators enter the Werner question.

**Theorem.** If $h>0$, the ordinary matrix rank satisfies
$$
 \operatorname{rank}Y\ \ge\ 2+(d-2)h.
$$
If $Y\in\sum_{i\in S}L_i$ and equality holds, then, after reordering the sites,
$$
 Y=Y_S\otimes gh^*
$$
for some nonzero spectator vectors on the complementary sites (the vectors may be entangled there and may differ). The extra membership hypothesis holds automatically when $\operatorname{rank}Y<d^2$. A matrix with no active sites has rank at least $d^2$ unless it is zero.

## An explicit matrix minor

Use row covectors $x_i$ and column vectors $y_i$ and the complex bilinear pairing $x_i y_i$. The product matrix element
$$
 F(x,y)=(\bigotimes_i x_i)Y(\bigotimes_i y_i)
       =\sum_i (x_i y_i) G_i(x_{\hat i},y_{\hat i})
$$
is separately linear in each local argument. At a point with $x_j y_j=0$ for every $j$, the value of $G_i$ depends only on the component with identity set $\{i\}$. Indeed terms with another identity evaluate to zero there; the decomposition can be obtained explicitly by assigning each graded component to one of its identity positions.

The rank-one matrices $yx$ with $xy=0$ span $M_d^0$. The off-diagonal units belong to the span, and the diagonal differences follow by expanding $(e_a+e_b)(e_a^*-e_b^*)$. Hence $G_i$ is generically nonzero on the product of incidence hypersurfaces for each active $i$. These hypersurfaces are irreducible: the bilinear form $xy$ has rank $d>1$ and cannot split as two linear factors. Their product is irreducible over $\mathbb C$, so all active coefficients are simultaneously nonzero at a generic point. Choose such a point with all local arguments nonzero. Use a basis and its dual at each site so that $x_i=e_0^*$ and $y_i=e_1$.

Start with the unvaried product row and column. For each active $i$, form $d-2$ additional product rows by replacing $x_i$ by $e_a^*$, $2\le a<d$. Form corresponding product columns by replacing $y_j$ by $e_b$. The matrix between the additional rows and columns has entries $\delta_{ij}\delta_{ab}G_i$; their pairings with the unvaried opposite argument all vanish. Finally fix one active $p$. Add the row with $x_p=e_1^*$ and the column with $y_p=e_0$. The unvaried row pairs with this last column to give $G_p$, and the last row pairs with the unvaried column to give $G_p$. Order the rows as unvaried, transverse, last and the columns as last, transverse, unvaried. This gives a block lower-triangular matrix with nonzero diagonal. Its order is $2+(d-2)h$, proving the rank bound. These are actual matrix rows and columns tested against product vectors. Calling them first derivatives gives the same minor by multilinearity.

## Removing inactive sites at equality

First suppose $Y\in\sum_{i\in S}L_i$ and the rank equals $r=2+(d-2)h$. A rank factorization writes $F(x,y)=U(x)V(y)$ for a row and column with $r$ logical coordinates; the entries on each side are multilinear homogeneous polynomials in the physical-site arguments on that side. In the invertible minor just constructed, the unvaried column and all transverse columns give $r-1$ independent logical vectors. Keep the active row arguments fixed. Vary every inactive row argument freely. The resulting $U$ annihilates all these $r-1$ columns: the active incidences still hold, even after any of the transverse column replacements. Each term in $F$ has an identity at some active site. Thus every one of these $U$ lies in the same one-dimensional annihilator.

For clarity, this alignment holds for generic active row arguments, not just one specially chosen tuple. Nonvanishing of the minor holds on a dense open set of the incidence product (the transverse vectors can be chosen on local basis charts). Its projection to the active row arguments is dense, because the incidence parameters project dominantly onto them. The proportionality of $U$ for any two choices of inactive arguments is a polynomial identity in those arguments and the active row arguments. It therefore holds everywhere.

Here is a way to remove the proportionality factors without a choice of gauge. Specialize the inactive arguments generically and divide the specialized tuple $U$ by the greatest common divisor of its entries. This gives a primitive polynomial tuple $R(x_S)$ on the active sites. The original tuple is a rational multiple of $R$. Primitivity is preserved when the inactive polynomial variables are adjoined. The denominator of the rational multiplier therefore divides every entry of a primitive tuple in the larger polynomial ring, so it is constant. Thus $U=g(x)R(x_S)$, with the scalar and tuple taken multihomogeneous. If $g$ had positive degree at an active site, then $R$ would be independent of that site, since the original degree was one. Every transverse row at that site would then be proportional to the unvaried row in the rank factorization, contradicting the same invertible minor. Consequently $g$ depends only on the inactive sites. Applying the column argument to $V$ gives its independent spectator scalar there. The two scalar polynomials are precisely the coefficient tensors of a ket and a bra on the complementary sites. This proves the claimed factorization.

To check the automatic membership assertion, contract each active site with an incident product row and column. The remaining matrix on the inactive sites has only components with at least two identity positions: terms with an identity on an active site vanished, and all singleton components on the inactive sites were zero by definition. A nonzero such matrix has rank at least $d^2$. Indeed, select a nonzero graded component of maximal traceless-site cardinality, contract those traceless sites against incident rank-one functionals nonvanishing on it, and only that component survives. The resulting matrix is a nonzero scalar multiple of the identity on at least two sites. Contraction by a product row and column cannot increase rank. If $\operatorname{rank}Y<d^2$, all the previous active-site contractions therefore vanish. Since the incident functionals span the traceless dual at each contracted site, the component of $Y$ traceless at every active site vanishes. This is exactly $Y\in\sum_{i\in S}L_i$. The same minimum-rank argument applies directly when $S$ is empty.

## Sharpness and the Werner dual

Put $E=|0\rangle\langle1|$ and let $Y_n$ be the sum of the $n$ terms with $I$ on one site and $E$ on every other site. All $n$ singleton components are active. The input $|1\cdots1\rangle$ maps to the sum of the $n$ words with one $1$ among zeros. The $n$ inputs with one $0$ among ones all map to $|0\cdots0\rangle$. Each of the $n(d-2)$ inputs with a single letter $a\ge2$ among ones maps to its corresponding word with that letter among zeros. These three domain and image blocks are mutually orthogonal; every other input maps to zero. Hence the nonzero singular values are $\sqrt n,\sqrt n$ and $n(d-2)$ copies of $1$. This realizes the rank bound for every $d\ge3$ and $n\ge1$.

In the qutrit Werner matrix-vector convention $H=I-|\Omega_3\rangle\langle\Omega_3|/2$, the positive operator $B=I-H^{\otimes n}$ acts by $3/2$ on the one-identity sector. Thus $\langle Y_n,B^+Y_n\rangle=(2/3)\|Y_n\|_F^2=2n$, exactly the sum of the squares of the two largest singular values. In other dimensions the identity-sector eigenvalue of $B$ is $d/2$, and the same arithmetic gives $(2/d)nd=2n$. For $d>4$ and $n\ge2$, $B$ also has negative eigenvalues, so this last arithmetic does not give the qutrit positive-operator duality in those dimensions.

For four qutrits the rank theorem excludes four active sites below rank six. At rank five, three active sites give equality and a rank-one spectator on the fourth. The rank-six example has four active sites and saturates the dual inequality; its mere rank and active set cannot give a strict dual gap. The rank theorem alone does not establish the weighted two-largest-singular-values inequality on arbitrary matrices in $K_4$.

For orthonormal incident rows and columns, choose a unitary basis at each site with the displayed first two directions. The product test rows are mutually orthonormal, as are the test columns. The same minor therefore gives the quantitative bound
$$
 \prod_{j=1}^{2+(d-2)h}s_j(Y)\ \ge\ |G_p|^2\prod_{i\in S}|G_i|^{d-2}.
$$
This follows by applying the operator norm of the corresponding exterior power to the two unit exterior products. [Direct qutrit replay for the equality example](../../checks/four-copy-werner/dual-rank/dicke.py)
