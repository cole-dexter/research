# Irreducibility of numerators of Cauchy permanents

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its written proofs.

The arguments are written proofs. The [supporting computation](../computations/permanent_check.py) checks finite instances by exact arithmetic.

[Ali’s question on MathOverflow](https://mathoverflow.net/questions/182939) asks for a closed form similar to the Cauchy determinant for the permanent of the entrywise squared Cauchy matrix. For complex numbers $z_i,w_j$ with $z_i\ne w_j$ for all $i,j$, and any positive integer $m$, write
$$
F_m(z,w)=\operatorname{per}\big[(z_i-w_j)^{-m}\big]_{i,j=1}^n .
$$
The question concerns $m=2$ and permits repeated nodes within either list. [JamesSlash’s earlier Left to Solve submission #260541](https://github.com/lefttosolve2/open-math-agents/pull/260541) already gives a finite formula for $F_2$ on that whole domain. It uses a signed sum of polynomial resultants involving Wronskians. For $n\ge2$ the same submission also rules out a representation $A(z)\prod_i B_i(w,z_i)$ on the whole domain, allowing arbitrary functions. See the [precise statement](https://github.com/JamesSlash/open-math-agents/blob/193b389cad8df2e4d09422c3c9d9f48aeb11edcd/statements/mo-182939.lean).

[Darij Grinberg’s comment](https://mathoverflow.net/questions/182939#comment458739_182939) raises the issue of polynomial factorization in larger sizes. We address this distinct question. **For every $m\ge 1$ and $n\ge 3$, the reduced numerator of $F_m$ is irreducible over $\mathbb C$, even after fixing the $w_j$ at any distinct values.** In particular there is no product decomposition of this numerator into lower-degree polynomials, even with each factor allowed to depend on all the variables. We also give an independent formula for $F_2$ using skew-symmetric determinants.

## The numerator

Let
$$
Q_m(z,w)=\prod_{i,j}(z_i-w_j)^m F_m(z,w)
=\sum_{\sigma\in S_n}\prod_i\prod_{j\ne\sigma(i)}(z_i-w_j)^m .
$$

**Theorem.** For $n\ge3$ and distinct fixed $w_1,\ldots,w_n\in\mathbb C$, the polynomial $Q_m$ is irreducible in $\mathbb C[z_1,\ldots,z_n]$. It is also irreducible with both lists of nodes indeterminate.

**Proof.** Fix the $w_j$ and suppose $Q_m=AB$. Consider a node $w_a$ and three distinct rows $i,j,k$. Write $u=z_i-w_a$, $v=z_j-w_a$, $s=z_k-w_a$. Work over the field of rational functions in the remaining row variables. The lowest homogeneous part in $u,v,s$ is
$$
c\big((uv)^m+(vs)^m+(su)^m\big),\qquad c\ne0. \tag{1}
$$
Indeed, exactly two of these rows contribute a factor of degree $m$ at the collision if the permutation assigns column $a$ to one of the three. Otherwise all three contribute such a factor. The three coefficients in (1) are equal by row symmetry. To see they are nonzero, specialize the other $n-3$ rows at distinct nodes different from $w_a$. Each such row is forced to take its own column. With one specified row of the triple assigned column $a$, the two orders of the remaining two columns give identical nonzero leading coefficients.

The form in (1) is irreducible. Invert the three variables in the Laurent polynomial ring and discard a monomial unit. This gives $u^m+v^m+s^m$, irreducible by Eisenstein in $u$ at $v-\zeta s$ for any $\zeta^m=-1$, since each linear factor of $v^m+s^m$ is simple. This polynomial stays irreducible upon inverting the variables. A polynomial that becomes a unit in the Laurent ring is a scalar times a monomial. The original form has no variable factor, so its Laurent irreducibility gives polynomial irreducibility.

Lowest homogeneous parts multiply. Consequently exactly one of $A,B$ vanishes identically at the triple collision. The other has nonzero constant term there as a polynomial in the remaining rows. Call the vanishing factor the factor chosen by this triple at $w_a$.

Consider any two rows of this triple, say $i,j$. The unchosen factor remains nonzero as a polynomial after setting just $z_i=z_j=w_a$, since its further restriction at the triple is nonzero. The polynomial $Q_m$ lies in the ideal $(z_i-w_a,z_j-w_a)^m$ because a permutation can assign column $a$ to at most one row. Taking lowest total degrees in the two increments shows that the chosen factor belongs to this same ideal. Thus any triples sharing a pair must choose the same factor. One can pass between any two triples by replacing one row at a time, so the choice depends only on the node $w_a$. Let $J$ consist of the indices $a$ assigned to $A$.

Leave $z_1$ free and place the other $n-1$ rows at all the distinct nodes except $w_b$. Only one permutation survives. The resulting polynomial is
$$
c_b\prod_{a\ne b}(z_1-w_a)^m,\qquad c_b\ne0.
$$
Its degree $m(n-1)$ equals the original degree in $z_1$. Neither factor can have lost degree, since their degrees add and specialization cannot raise either one. For each $a\ne b$ another row sits at $w_a$, so the pair ideal just proved forces the assigned factor to contain $(z_1-w_a)^m$ after specialization. This accounts for the entire multiplicity. Thus
$$
\deg_{z_1} A=m\,|J\setminus\{b\}|.
$$
The left side is independent of $b$. If $J$ were nonempty and proper, taking $b$ inside and outside $J$ would give two different degrees. Hence $J$ is empty or contains every column. Leaving any other row free gives the same conclusion with the same $J$. One factor is therefore independent of all rows and is constant.

The argument works over any field extension of $\mathbb C$ containing the distinct nodes. In particular it works over $\mathbb C(w_1,\ldots,w_n)$. The coefficient of $\prod_i z_i^{m(n-1)}$ is $n!$, a nonzero constant. Gauss’s lemma now gives irreducibility in all $2n$ variables. This proves the theorem.

The numerator has degree $m(n-1)$ in each row, so the irreducible polynomial $Q_m$ cannot divide a linear denominator factor when $n\ge3$. This verifies that the fraction is reduced. For $n=1$ the numerator is $1$. For $n=2$ put $L=(z_1-w_1)(z_2-w_2)$ and $M=(z_1-w_2)(z_2-w_1)$. Then $Q_m=L^m+M^m$. In particular $Q_2=(L+\mathrm iM)(L-\mathrm iM)$, so the size-two numerator does factor over the complex numbers. For fixed distinct real nodes the same numerator is irreducible over $\mathbb R$. Indeed, $L\pm\mathrm iM$ have bidegree $(1,1)$ in the two row variables. Their coefficient matrices have rank two in the bases $z_i-w_1,z_i-w_2$, excluding factorization into separate linear factors in the two variables. The two irreducible factors are nonassociate and interchanged by conjugation.

## A determinant formula for the square

First take all $2n$ nodes distinct and let $Z,W$ be the two sets of nodes. For any subset $S$ of the nodes put
$$
D(S)=\det K(S),\qquad
K(S)_{ab}=\begin{cases}
1/(a-b)&a\ne b,\\
0&a=b
\end{cases}
\quad (a,b\in S).
$$
Use $D(\varnothing)=1$. For $n\ge1$,
$$
\boxed{\displaystyle
F_2(z,w)=
\sum_{\substack{S\subseteq Z\\ |S|\text{ even}}}
(-1)^{|S|/2}D(S) D\big((Z\cup W)\setminus S\big).} \tag{2}
$$

To prove (2), expand $D(S)$ by permutations. Fixed points contribute zero. On a given block of at least three vertices, the sum over all cycles on the block vanishes. Indeed, remove one specified vertex $c$. For any cycle on the remaining vertices, reinserting $c$ into an arc $a\to b$ multiplies the product of its matrix entries by
$$
\frac{a-b}{(a-c)(c-b)}=\frac{1}{a-c}-\frac{1}{b-c}.
$$
This sums to zero over the arcs. The sign is constant for cycles on the same block. Grouping permutations by the vertex sets of their cycles thus leaves only transpositions. Each contributes $-K_{ab}K_{ba}=1/(a-b)^2$ including its sign. Hence $D(S)$ is the sum over perfect matchings of $S$ of the products of these edge weights.

In (2), a perfect matching of $Z\cup W$ with $r$ edges internal to $Z$ occurs once for each choice of a subset of those edges, whose endpoints form $S$. Its total coefficient is $(1-1)^r$. Surviving matchings pair every vertex of $Z$ to one of $W$, exactly the permutations in the permanent.

If nodes repeat within either list, take the removable limit of the whole sum. One can also evaluate it by finite interpolation. Set $z_i(t)=z_i+it$ and $w_j(t)=w_j+(n+j)t$ where $i,j$ denote integer indices. Put
$$
L(t)=\prod_{i,j}(z_i(t)-w_j(t))^2,\qquad d=2n(n-1).
$$
Then $L(t) F_2(z(t),w(t))$ is a polynomial of degree at most $d$ by cancellation in each summand of the permanent. Choose any $d+1$ distinct nonzero values $t_k$ avoiding collisions of the moving nodes. Only finitely many values are forbidden. With $E(t_k)$ given by (2) at those nodes, interpolation gives
$$
F_2(z,w)=\frac{1}{L(0)}
\sum_k L(t_k)E(t_k)\prod_{\ell\ne k}\frac{-t_\ell}{t_k-t_\ell}.
$$

## Related formulas

For $C_{ij}=1/(z_i-w_j)$, Borchardt’s identity gives $\operatorname{per} C=\det[C_{ij}^2]/\det C$. See [Chavez, Adam, Ayers and Miranda-Quintana, *Inductive Proof of Borchardt’s Theorem*](https://arxiv.org/abs/2309.05886). Each column variable appears exactly once in each permanent term, so this also yields the compact differential formula
$$
F_2=\frac{\partial^n}{\partial w_1\cdots\partial w_n}
\left(\frac{\det[C_{ij}^2]}{\det C}\right).
$$
The identity holds as a rational function. At repeated nodes the quotient is understood after cancellation.

[Anwar, *Closed formulas for the permanents of structured matrices*](https://arxiv.org/abs/2611.17812), Theorem 3.3, treats a Cauchy kernel plus a polynomial of bounded degrees. Such a perturbation retains a simple pole, whereas the kernel here has a double pole. Formula (2) gives an arithmetic expression tailored to that double pole. It has $2^{n-1}$ terms. The irreducibility theorem leaves open the possibility of a more efficient determinant formula.
