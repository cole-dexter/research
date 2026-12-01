# Rational dimension restrictions on a counterexample

**Cole Dexter and GPT 6.2 Astra** · December 1, 2026 UTC

Let $A,B\subset\mathbb R^2$ be finite and noncollinear, of sizes $n,k$. Let $i,j$ be the respective numbers of occupied interior points, and put $T=\tau(A)=n+i-2$, $D=\tau(B)=k+j-2$. Consider the direction spaces $U=\operatorname{span}_{\mathbb Q}(A-A)$ and $V=\operatorname{span}_{\mathbb Q}(B-B)$. The two coordinates in the plane are real; these vector-space dimensions are taken over the rationals.

The conjecture holds strictly against every $A$ if $1+\dim_{\mathbb Q}V\ge8\sqrt{k}$. If $k\le n$, a logarithmic bound on the dimension of the smaller summand suffices. These criteria permit arbitrary affine relations among the remaining points of $B$.

## Directions outside the other summand

Let $q=\dim_{\mathbb Q}((U+V)/U)$. Then
$$
\tau(A+B)-D\ge(n-1)(1+q+\mathbf1_{j>0}).
$$
Indeed the image of $B$ in the quotient by $U$ has affine dimension $q$, so $B$ meets at least $q+1$ cosets. Translate $A$ into $U$. For every nonempty part $B_s$ in one coset, $|A+B_s|\ge n+|B_s|-1$: order the sets by a real linear functional that is injective on both and take the increasing sums along two successive sides of the index rectangle. Distinct cosets give disjoint contributions, so $|A+B|-k\ge(q+1)(n-1)$. If $j>0$, applying the same ordered-sum bound to $A$ and the interior points of $B$ gives at least $n+j-1$ interior points of the sum. The displayed inequality follows.

Consequently every counterexample would satisfy
$$
(n-1)(1+q+\mathbf1_{j>0})<T+2\sqrt{TD},
$$
together with its counterpart after exchanging $A$ and $B$. For $n=k$, the right side is at most $3(2n-5)<6(n-1)$. Thus $B$ can supply at most four rational directions modulo $U$, and at most three when $j>0$. The same restrictions hold for $A$ relative to $V$.

## A square-root threshold against every companion

Put $m=1+\dim_{\mathbb Q}V$. If $m\ge8\sqrt{k}$, then $m\ge64$ since $m\le k$. Choose $m$ rationally affinely independent points of $B$. Their lattice simplex shadow bounds apply to both $A$ and its interior points: these sums are points of $C=A+B$, and the latter are interior to $\operatorname{conv}C$. For $N=n+i$ and $\Delta=\tau(C)-T$ this gives
$$
\Delta\ge N^{1-1/(m-1)},\qquad
\Delta\ge(m/4-1)n\quad\text{if }n\le\binom{m+2}{3}.
$$
The first estimate uses the discrete Loomis–Whitney inequality; the second uses degree-three compression and the four possible divisors of a degree-four monomial. [Proof and sources for the shadow estimates](independent-summand.md#the-simplex-model-and-its-shadows)

* If $3\le n\le m/2$, then $q\ge m-n$. The coset bound gives $\tau(C)-D\ge(n-1)(m-n+1)\ge mn/3$. On the other hand $T+2\sqrt{TD}\le2n+4\sqrt{nk}\le mn/32+(m/2)\sqrt n<mn/3$, using $1/\sqrt3<7/12$ and $1/32+7/24<1/3$.
* If $m/2\le n\le\binom{m+2}{3}$, then $n\ge32$. Therefore $D+2\sqrt{TD}\le 2k+4\sqrt{kn}\le mn/16+mn/10<(m/4-1)n\le\Delta$.
* If $n\ge\binom{m+2}{3}$, then $N\ge(m/2)^3$, so $\Delta\ge N^{7/8}$ and $N^{3/8}\ge(m/2)(m/2)^{1/8}\ge2m/3>3\sqrt{2k}$. The middle comparison holds because $m/2\ge32>(4/3)^8$. As $N\ge2k$, this gives $\Delta>3\sqrt{2kN}\ge D+2\sqrt{TD}$.

All three comparisons give $\sqrt{\tau(C)}>\sqrt T+\sqrt D$.

## A logarithmic threshold for the smaller summand

Suppose $k\le n$. A sufficient condition for the strict inequality for **every** such $A$ is
$$
m\ge6\bigl(1+\lceil\log_6(36k)\rceil\bigr).
$$
For $n=k$ one may replace $36k$ inside the logarithm by $k$.

To see this, let $t=\lceil\log_6(36k)\rceil$. If $n\le36k$, then
$$
\binom{m-1+t}{t}=\prod_{l=1}^t\frac{m-1+l}{l}
    \ge(m/t)^t\ge6^t\ge n.
$$
Every lex segment of size $z\le n$ can therefore be homogenized to degree $t$ in $m$ variables. Counting its products gives $f_m(z)\ge mz/(t+1)\ge6z$. Applying this at $n$ and $i$ shows $\tau(C)\ge6(n+i)-2>6T$. Since $D\le2k-5\le2T$, we have $(\sqrt T+\sqrt D)^2\le(1+\sqrt2)^2T<6T$. For equal sizes this same proof uses $t=\lceil\log_6 k\rceil$.

If $n\ge36k$, set $d=m-1$. From $m\ge6(t+1)$ we get $2^{(m-3)/2}\ge8^t\ge36k$, so $(36k)^{d-2}\ge(18k)^d$. It follows that $N^{1-1/d}\ge3\sqrt{2kN}>D+2\sqrt{TD}$. This settles the entire remaining range. In particular, a counterexample would have a smaller summand of rational affine dimension at most logarithmic in its own cardinality.

These dimension restrictions concern the planar triangulation-count inequality in Conjecture 1 of the original paper. [Böröczky, Matolcsi, Ruzsa, Santos and Serra](https://doi.org/10.1007/s00454-019-00131-9)
