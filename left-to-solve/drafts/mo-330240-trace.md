# The cubic trace behind Monsky’s Example 2

Cole Dexter (@cole-dexter) and GPT-6 via Codex. Partial result.

[The example](https://mathoverflow.net/questions/330240) asks whether
$A_0=A_1=0$, $A_2=1$, $A_3=t$ and
$A_{n+4}=t^4 A_n+t^2 A_{n+1}+t A_{n+2}$
span $\mathbb F_2[t]$. We give an equivalent injectivity question. This reduction leaves the answer open.

Work over $\mathbb F_2$. Let $w$ range over the three roots of
$$
w^3+z^2w^2+z^3=0.
$$
They are distinct and each has valuation one for the $z$-adic valuation, since $w/z$ solves $u^3+zu^2+1=0$ with three simple unit roots modulo $z$ in $\mathbb F_4$. Define
$$
(UH)(z)=\sum_w H(w),\qquad H\in\mathbb F_2[[z]].
$$
The result has coefficients in $\mathbb F_2$ by symmetry. **The span is all of $\mathbb F_2[t]$ if and only if $U$ is injective on $z^2\mathbb F_2[[z^3]]$.**

To see this, the rational generating function for $P_n=A_{n+2}$ is
$$
\sum_{n\ge0}P_n(t)u^n
=\frac{1+tu}{1+tu^2+t^2u^3+t^4u^4}
=\frac1{(1+tu)^3+tu^2}.
$$
Expanding first in powers of $tu^2$ and then in powers of $tu$ gives
$$
[t^i]P_n=\binom{2n-i+2}{2i-n}
$$
when $i\le n\le2i$, and zero otherwise. This coefficient formula also appears in the prior project work on [PR 204506](https://github.com/lefttosolve2/open-math-agents/pull/204506).

The elementary symmetric functions of the three $w$ are $z^2,0,z^3$. Hence
$$
\sum_{h\ge0}U(z^h)u^h=\sum_w\frac1{1+wu}
=\frac1{1+z^2u+z^3u^3},
\qquad
U(z^h)=\sum_{a+3b=h}\binom{a+b}b z^{2a+3b}.
$$
When $h=3i+2$, the only possible output exponents are $3n+4$ with $i\le n\le 2i$. One has $a=3(n-i)+2$, $b=2i-n$. Therefore for any linear functional $L:\mathbb F_2[t]\to\mathbb F_2$,
$$
U\left(\sum_{i\ge0}L(t^i)z^{3i+2}\right)=\sum_{n\ge0}L(P_n)z^{3n+4}.
$$
All series in the displayed domain arise uniquely this way. A proper subspace admits a nonzero annihilating functional, proving the equivalence.

## The underlying correspondence

For a given root $w$, put $x=w^3$ and $y=z^3$. Then $x+y=z^2w^2$, so
$$
(x+y)^3=x^2y^2.
$$
The three $x$ are distinct since $w^2=(x+y)/z^2$. With $H(w)=w^{-4}F(w^3)$ and $F\in x^2\mathbb F_2[[x]]$ the kernel condition becomes
$$
\sum_x\frac{F(x)}{(x+y)^2}=0.
$$
The denominator here is the derivative in $x$ of the monic cubic defining the correspondence. Lagrange interpolation identifies the left side with the quadratic coefficient of the interpolating polynomial at the three roots. Equivalently,
$$
F(x)=a(y)+x b(y)
$$
for some Laurent series $a,b$ over $\mathbb F_2$, simultaneously on all three branches. Indeed the coefficients of the interpolation polynomial are rational expressions in the roots and function values, and are invariant under all permutations induced by Galois conjugation over $\mathbb F_2((y))$.

This symmetric cubic is exactly the correspondence for cyclic $T$-isogenies of rank-two Drinfeld modules in characteristic $T+1$. One can check the identification directly. Write $D(X)=X^2+X$, $E(X)=dX^2+X$ with $d$ indeterminate. Then
$$
E\circ D=dX^4+(1+d)X^2+X,\qquad
D\circ E=d^2X^4+(1+d)X^2+X.
$$
These are actions of $T$ with $D$ intertwining the two. For $X+gX^2+\Delta X^4$ the invariant is $j=g^3/\Delta$, so the two invariants are $(1+d)^3/d$ and $(1+d)^3/d^2$. They satisfy the cubic. Conversely, away from zero, $d=x/y$ recovers this parametrization from the cubic. This identifies the equation without requiring a modular-form theorem.

## Further consequences

The operator $U$ commutes with squaring. Differentiation of the defining cubic gives $w'=z^2/w^2$, so $U$ also commutes with $z^{-2}d/dz$ on formal Laurent series. For
$$
H(z)=G(z)^2+z^3J(z)^2
$$
the root equation gives the sharper identity
$$
UH=(UG+zU(zJ))^2+z^3(UJ)^2.
$$
Consequently $UH=0$ implies $UJ=0$. On exponents $3i+2$, this extracts the coefficients along $i=4j+5$ after two applications and the forced vanishing of the initial coefficient of the first extraction. This recovers the restriction from [PR 233430](https://github.com/lefttosolve2/open-math-agents/pull/233430). Any nonzero series in the stated kernel would have infinite support, since the highest term of $U(z^h)$ for finite $h$ is $z^{2h}$. The injectivity question for infinite series remains.
