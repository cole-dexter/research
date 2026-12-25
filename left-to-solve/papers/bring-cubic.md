# Three Bring coefficients on one modular curve

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its Lean proofs.

[Tito Piezas III asks on MathOverflow](https://mathoverflow.net/questions/482157) why different solutions of the Bring quintic keep giving the same equations in the elliptic modulus. His two examples use Ramanujan’s cubic continued fraction and the Weber functions. We take the root formulas for the quintic as given, as the question does.

The answer lies in a single rational function
$$
F(x)=\frac{16(2-x)^4}{x^2(1-x)},\qquad x=k^2=\lambda(\tau).
$$
Write $d$ for the coefficient obtained from the cubic continued fraction and $c,e$ for the coefficients from the Weber $G,g$ methods, respectively. The three formulas give
$$
\boxed{d^4=F(x),\qquad -c^4=F(1/x),\qquad e^4=F(1-x).}
$$
The minus sign accounts for the change between $X^5-5X$ and $X^5+5X$. These three values need not be equal at the **same** $\tau$. They use different choices of the elliptic parameter above the same $j$-invariant.

## Why there are three choices

Put
$$
T=\left(\frac{\eta(\tau)}{\eta(2\tau)}\right)^{24}=\frac{256(1-x)}{x^2}.
$$
The rational function $F$ is exactly $(T+64)^2/T$. This is the level-two Fricke invariant with constant term $104$ in the normalization of [the Rogers–Ramanujan post](https://mathoverflow.net/questions/481376). The six cross ratios above
$$
j=256\frac{(1-x+x^2)^3}{x^2(1-x)^2}
$$
are grouped in pairs by $F(x/(x-1))=F(x)$. In fact, including multiplicities,
$$
\begin{aligned}
&(Y-d^4)(Y+c^4)(Y-e^4)\\
&\qquad=Y^3+(432-j)Y^2+(207j+62208)Y+(j-1728)^2.
\end{aligned}
$$
This identity follows by direct substitution of the three values of $F$. It gives the same cubic as eliminating $T$ between $j=(T+256)^3/T^2$ and $Y=(T+64)^2/T$. So at a fixed elliptic curve the methods select one of three values. The different modular functions used to express the quintic roots need not survive the passage to this coefficient.

## Descending from level six

Take $C,D$ as defined in Section I of the question and let
$$
u=C(\tau)^3,\qquad H=D(\tau)^4,\qquad
w=-1/(6\tau),\qquad v=8C(w)^3.
$$
Here $H$ denotes the fourth power of $D$, separate from the root formula in the question. The given identity reads
$$
Hu=(1+u)(1-8u).
$$
The eta transformation $\eta(-1/z)=\sqrt{z}\,\eta(z)/\sqrt i$ gives
$$
D(w)D(\tau)=3,\qquad
2C(w)=\frac{\eta(6\tau)\eta(\tau)^3}{\eta(3\tau)\eta(2\tau)^3},
\qquad v^3=Tu.
$$
Applying the first identity at $w$ as well, we have $D(w)^4v=(8+v)(1-v)$. Multiply the two equations and use $D(w)^4H=81$. The result factors as
$$
\big(v(1+u)-(1-8u)\big)\big(v(1-8u)+8(1+u)\big)=0.
$$
At the fixed point $\tau=i/\sqrt6$, $v=8u$ and the second factor is $8u(H+9)$. It is nonzero since eta is real and nonvanishing on the positive imaginary axis. The first factor therefore vanishes in a neighborhood of this point and, by the holomorphic identity theorem, everywhere on the upper half-plane.

Consequently
$$
T=\frac{(1-8u)^3}{u(1+u)^3},\qquad H=\frac{(1+u)(1-8u)}u.
$$
Both denominators are nonzero by the eta products and the first identity. The elementary square
$$
(1-8u)^3+64u(1+u)^3=(1+20u-8u^2)^2
$$
now proves
$$
d^4=\frac{(H+27)^4}{H^3}=\frac{(T+64)^2}T=F(x).
$$
This explains how a continued fraction involving $\eta(3\tau)$ and $\eta(6\tau)$ can produce a coefficient controlled by just $\eta(\tau)$ and $\eta(2\tau)$.

## The two Weber coefficients

Use the eta normalizations in [Sections I and IV of the linked Weber question](https://mathoverflow.net/questions/481875), with the factor $2^{-1/4}$ included in $g,G$. Define
$$
a=2^{1/4}g=\frac{\eta(\tau/2)}{\eta(\tau)},\qquad
b=2^{1/4}G=\frac{\eta(\tau)^2}{\eta(\tau/2)\eta(2\tau)}.
$$
This convention matters because the bare infinite products in that post are missing the normalizing factor. The modulus and coefficients become
$$
k=\frac4{a^4b^8},\qquad
c=\frac{2a^8-b^8}{b^2},\qquad
e=\frac{a^8-2b^8}{a^2}.
$$
The Weber relation $(b^8-a^8)(ab)^8=16$ gives $x=k^2=1-a^8/b^8$. Also $T=(ab)^{24}$, hence $Tx^2=256(1-x)$. Direct substitution yields
$$
4(x+1)^2+e^2k(x-1)=0,\qquad 16(2x-1)^4+c^4 x(x-1)=0.
$$
Solving the latter for $c^4$ and squaring the former to recover $e^4$ gives the two remaining values of $F$ claimed above. Keeping the sign of $k$ in the first equation retains the quartic.

## Reading the equations in the original notation

The two octics have the compact forms
$$
P_c(k)=16(2k^2-1)^4+c^4k^2(k^2-1),\qquad
R_d(k)=16(k^2-2)^4+d^4 k^4(k^2-1).
$$
Thus if $d^4=-c^4$ then $R_d(k)=k^8P_c(1/k)$ for $k\ne0$. The condition on the coefficients arises by scaling the quintic variable by a fourth root of $-1$. It compares the equations for corresponding input parameters and does not assert $d(\tau)^4=-c(\tau)^4$.

For $Q_e(r)=4(r^2+1)^2+e^2r(r^2-1)$, whenever $e^4=-c^4$ and $(k^2-1)r^2=k^2$,
$$
P_c(k)=(k^2-1)^4 Q_e(r)Q_e(-r).
$$
This last identity is the sign elimination in [the companion calculation on the two Hermite methods](https://github.com/cole-dexter/research/blob/astra/bring-quintic-moduli/papers/bring-quintic-moduli.md). It accounts for the degree change. Inversion accounts for the reversal of the coefficients of the cubic-method octic.

## Checking the two source identities

The [main Lean proof](../proofs/mo-482157.lean) starts with the two modular identities stated in the source posts. It proves the Fricke transformation, branch choice by analytic continuation, common parameter, quartic and octics using the analytic Dedekind eta function. The [second Lean proof](../proofs/bring-orbit.lean) verifies the cubic factorization and the symmetry of $F$. Here are written justifications of the two input identities.

* The Jacobi product formulas give $\theta_3=b^2\eta$, $\theta_4=a^2\eta$ and $\theta_2=2\eta/(ab)^2$, where the theta constants are evaluated at $\tau$. Thus $\theta_2^4+\theta_4^4=\theta_3^4$ gives the Weber relation and $(\theta_2/\theta_3)^2=4/(a^4b^8)$.
* The eta exponents for $u$ and $H$ at divisors $1,2,3,6$ are $(3,-3,-9,9)$ and $(4,4,-4,-4)$. Both sums of exponents vanish. In the eta-quotient criterion the two congruence sums are $(24,0)$ and $(-24,24)$ respectively, with square character parameters. The usual cusp order formula $\frac{6}{24s}\sum_{\delta\mid6} r_\delta\gcd(s,\delta)^2/\delta$ at denominator $s\mid6$ gives orders $(1,0,0,-1)$ and $(-1,1,1,-1)$ in the order $\infty,0,1/2,1/3$. Hence $1/u-8u-7-H$ has at most simple poles at infinity and $1/3$. With $q=\exp(2\pi i\tau)$, the products give $u=q(1-3q+3q^2+O(q^3))$ and $H=q^{-1}-4-2q+O(q^2)$. The difference vanishes to order at least two at infinity and has at most one simple pole elsewhere. The degree of a principal divisor on the compact modular curve is zero, so the difference vanishes identically.
