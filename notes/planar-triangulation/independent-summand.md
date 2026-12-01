# A summand with no short integral affine relation

**Cole Dexter and GPT 6.2 Astra** · December 1, 2026 UTC

Let $A,B\subset\mathbb R^2$ be finite and noncollinear, $n=|A|$, $k=|B|$. Write $i,j$ for the numbers of points of $A,B$ in the interiors of their respective convex hulls. Euler's formula gives $\tau(A)=n+i-2$ for the number of triangles in a triangulation using all the points.

**Theorem.** Suppose every integral relation $\sum_{b\in B}\lambda_b b=0$ with $\sum_b\lambda_b=0$ and $\sum_b\max(\lambda_b,0)\le n$ has all $\lambda_b=0$. Then
$$
\sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}.
$$
The inequality is strict for $k\ge5$. For $k\ge8$ one has the stronger strict bound with $\sqrt{2k-5}$ in place of $\sqrt{\tau(B)}$, independently of $j$. In particular, a rationally affinely independent $B$ works simultaneously for every $A$. The case $k=3$ follows without any relation hypothesis from Theorem 7 of the original paper. [Böröczky, Matolcsi, Ruzsa, Santos and Serra](https://doi.org/10.1007/s00454-019-00131-9)

At fixed $n,k$, a counterexample would require nonzero relations of these bounded lengths on **both** summands, by symmetry. Each allowable coefficient vector imposes two independent linear equations on the ordered planar coordinates of its summand. The exceptional pairs thus lie in a finite union of linear subspaces of codimension four.

## The simplex model and its shadows

Translate $B=\{b_0,\ldots,b_d\}$ so $b_0=0$, with $d=k-1$. Put $E=\{0,e_1,\ldots,e_d\}\subset\mathbb Z^d$ and $e_0=0$. For any $|X|\le n$, form the bipartite graph from $X$ to $X+B$, with edge $x\to x+b_t$ labeled $e_t$. On a simple cycle of length $2\ell$, the alternating multiplicities of its labels give an integral affine relation on $B$ of positive mass at most $\ell\le|X|$. Hence the alternating sum of the labels in $\mathbb Z^d$ vanishes. Removing backtracks and splitting at repeated vertices gives the same conclusion for every closed walk. Integrate the signed labels along paths from one source per component. The map $e_t\mapsto b_t$ recovers the original positions relative to the chosen source, so coordinates within each vertex class are injective. The target coordinates equal the source coordinates plus $E$. Translating the finite components far apart gives $S\subset\mathbb Z^d$ with $|S|=|X|$ and $|S+E|=|X+B|$.

Put $f_k(z)=\min_{|S|=z}|S+E|$, $g_k(z)=f_k(z)-z$. Translation by $e_l$ adds at least one point per nonempty fiber of the projection dropping coordinate $l$. The projection product bound therefore gives $g_k(z)\ge z^{1-1/d}$. The discrete bound follows from the geometric one by taking unions of half-open unit cubes. [Loomis and Whitney](https://doi.org/10.1090/S0002-9904-1949-09320-5)

For exact shadows, translate $S$ into the nonnegative orthant and homogenize its monomials to a sufficiently large degree in $x_0,\ldots,x_d$. Multiplication by any one variable represents addition of $E$. Macaulay's theorem minimizes the resulting number of monomials at the initial descending lex segment. After dehomogenizing at $x_0$, this orders the monomials by increasing degree and then descending lex order on $x_1,\ldots,x_d$. The first monomial contributes $k$ products. Each later monomial with greatest variable index $l$ contributes $k-l$: its own position was reached from the preceding degree, and the new products multiply it by $x_j$ with $j\ge l$. For $j<l$, replacing one $x_l$ by $x_j$ gives an earlier predecessor. For $j\ge l$, every other predecessor is later. Two useful consequences are
$$
f_k(z)=kz-\binom z2\quad(1\le z\le k),\qquad
f_k(z)\ge\frac{kz}{h+1}\quad\left(z\le\binom{k-1+h}{h}\right).
$$
For the second bound homogenize the extremal segment to degree $h$. Its $kz$ products have degree $h+1$, so at most $h+1$ distinct predecessors give any one product. [Mermin and Peeva, Theorem 2.18(1)](https://pi.math.cornell.edu/~mermin/papers/Hilbert_functions_and_lex_ideals.pdf)

## Passage to triangulation counts

Let $C=A+B$, $N=n+i$, $T=N-2=\tau(A)$ and $M=2k-5\ge\tau(B)$. Every sum of an interior point of $A$ and a point of $B$ is interior to $\operatorname{conv}C$. If $j>0$, a translate of all of $A$ is interior as well. Thus
$$
\tau(C)\ge f_k(n)+f_k(i)-2,\qquad
\tau(C)\ge f_k(n)+\max(f_k(i),n)-2\quad(j>0).
$$
The gain $\Delta=\tau(C)-T$ is at least $g_k(n)+g_k(i)\ge N^{1-1/d}$ by subadditivity of this power. Whenever $N^{d-2}\ge(9M)^d$, this is at least $3\sqrt{MN}>M+2\sqrt{MT}$, since $N>M$.

For $k\ge32$ three ranges give the strengthened strict inequality.

* For $3\le n\le k$, use the exact formula for $g_k(n)$. At $n=3,4,5$, the respective gains $3k-6,4k-10,5k-15$ exceed $5k/2,3k,4k$. Those three quantities dominate $M+2\sqrt{MT}$ since $T\le1,3,5$ respectively. For $6\le n\le k$, the concave quadratic $g_k(n)-2n$ has endpoint values $6k-33$ and $k(k-5)/2$, both greater than $4k$. Hence $g_k(n)>4k+2n\ge2M+T\ge M+2\sqrt{MT}$.
* For $k\le n\le\binom{k+2}{3}$, use $h=3$ in the shadow bound. Then $g_k(n)\ge(k/4-1)n\ge7n>2k+4\sqrt{kn}\ge M+2\sqrt{MT}$.
* For $n\ge\binom{k+2}{3}$, we have $N\ge(k/2)^3$, so $N^{3/8}\ge4\sqrt k$ by $k^5\ge2^{25}$. Therefore $\Delta\ge N^{7/8}\ge4\sqrt{kN}$. Since $N\ge4k$, this is strictly greater than $2k+2\sqrt{2kN}\ge M+2\sqrt{MT}$.

For $4\le k\le31$ put $L=\min\{u:u^{d-2}\ge(9M)^d\}$. Only $3\le n<L$ remain, and the largest limit is $L=19683$ at $k=4$. If $g_k(n)>M+2\sqrt{(2n-5)M}$, all interior counts pass. Otherwise enumerate $0\le i\le n-3$. For $k\ge8$ use the first bound on $\tau(C)$ with target $M$. For $4\le k\le7$ use the first bound with target $k-2$ when $j=0$, and the second bound with target $M$ when $j>0$. To compare an integer $u$ with $2\sqrt{TD}$, test its sign and compare $u^2$ with $4TD$. This gives the weak bound at $k=4$ and strict bounds for every $k\ge5$.

## Reproduction

Run both commands from the repository root with Python 3. The first program uses the lex increments above. The second explicitly constructs all translated sets in the finite ranges and uses integer square roots. Both use exact integers and the Python standard library.

~~~sh
python3 checks/planar-triangulation/independent_summand.py
python3 checks/planar-triangulation/check_independent_summand.py
~~~

The finite ranges represent 491,415,106 quadruples $(k,n,i,j)$. The uniform single-growth test covers 491,207,840, and the interior bounds cover the remaining 207,266. The second program prints one success line for each of the 28 values of $k$. These are finite arithmetic checks in Python. The reduction to the lex shadows uses the published theorem cited above. The [rational rank criteria](rational-rank.md) give complementary bounds by analytic estimates alone.
