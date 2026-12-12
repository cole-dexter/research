# The Rogers–Ramanujan functions as algebraic functions of the elliptic modulus

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and the accompanying Lean proof.

[Paramanand Singh's question](https://mathoverflow.net/questions/181861) asks for formulas for $G$ and $H$ in terms of the complete elliptic integral $K$ and its modulus $k$. The two modular normalizations have weight zero. Each is algebraic of **degree exactly 360** over $\mathbb C(k)$, and each generates the same function field. We give a sequence of small equations that selects the required branches. For the original $G$ and $H$, the powers of the nome are essential. Neither function can equal $(2K/\pi)^s$ times an algebraic function of $k$, even for arbitrary complex $s$.

## Formulas

Let $\tau$ lie in the upper half-plane, put $z=\tau/2$, and use $q^a=\exp(\pi i a\tau)$. Our conventions are

$$
q=e^{\pi i\tau}=e^{2\pi iz},\qquad
k=\frac{\theta_2(0\mid\tau)^2}{\theta_3(0\mid\tau)^2},\qquad
D=\frac{2K}{\pi}=\theta_3(0\mid\tau)^2 .
$$

For $0<q<1$ take $\tau$ positive imaginary. Then $0<k<1$, $K=K(k)=\int_0^{\pi/2}(1-k^2\sin^2 u)^{-1/2}\,du$, and $q=\exp(-\pi K'/K)$ with $K'=K(\sqrt{1-k^2})$. See [DLMF 20.9.1–2](https://dlmf.nist.gov/20.9#E1) and [23.15.1–2](https://dlmf.nist.gov/23.15#E1). The theta formulas specify the continuations.

Write $P_a=\prod_{n\ge0}(1-q^{5n+a})$ and use the products from the question,

$$
G=\frac1{P_1P_4},\qquad H=\frac1{P_2P_3},\qquad
A=q^{-1/60}G,\qquad B=q^{11/60}H.
$$

Compute the following quantities in order.

$$
\begin{aligned}
j&=\frac{16(1+14k^2+k^4)^3}{k^2(1-k^2)^4},\\
(t^2+250t+3125)^3&=jt^5,\\
R^{10}+(t+11)R^5&=1,\\
A^{12}&=\frac1{tR^6},\qquad B=RA.
\end{aligned} \tag{1}
$$

For $0<k<1$ the root $t$ is positive. Choose the **larger** positive root for $k<3-2\sqrt2$ and the **smaller** one for $k>3-2\sqrt2$. At equality take $t=250+125\sqrt5$. Take $R$ and $A$ positive. The original functions are

$$
G=e^{-\pi K'/(60K)}A,\qquad H=e^{11\pi K'/(60K)}B.
$$

For complex arguments start at the cusp with $t\sim q^{-1}$, $R\sim q^{1/5}$, $A\sim q^{-1/60}$ and continue in $\tau$. The asymptotics determine unique germs. Indeed the equation for $1/t$ in terms of $1/j$ has a simple zero at the origin, as does the equation for $R^5$ in terms of $1/t$. The leading coefficients fix the roots of unity. The product identities below give holomorphic continuations throughout the upper half-plane, including points where algebraic roots coincide.

## Derivation and choice of branch

The classical inputs are Rogers' product, the icosahedral equation and the eta identity in [W. Duke, *Continued Fractions and Modular Functions*](https://www.math.ucla.edu/~wdduke/preprints/bams4.pdf), equations (4.1), (2.5) and (7.7). See also [J. M. Campbell, equations (3) and (12)](https://arxiv.org/abs/2402.02546). A [related MathOverflow post, Part I](https://mathoverflow.net/questions/210970) already records hypergeometric expressions for $A,B$ in terms of $j$. Here we extract the algebraic equations over the nome's modulus, determine their field degree and examine what happens on removing the normalizations.

Write $j=j(z)$ with the normalization $j=q^{-1}+744+\cdots$. For $\lambda=\theta_2(0\mid z)^4/\theta_3(0\mid z)^4$,

$$
j=256\frac{(1-\lambda+\lambda^2)^3}{\lambda^2(1-\lambda)^2},
\qquad \lambda=\frac{4k}{(1+k)^2}.
$$

The first formula is the standard lambda expression (see Campbell immediately after (12)). For the second, splitting the double theta sums by parity of the sum and difference of the indices gives

$$
\theta_3(0\mid z)^2=\theta_3(0\mid\tau)^2+\theta_2(0\mid\tau)^2,
\qquad
\theta_2(0\mid z)^2=2\theta_2(0\mid\tau)\theta_3(0\mid\tau).
$$

Indeed the half-sum and half-difference of two integers are both integral or both half-integral. For two half-integers exactly one is integral. This proves the first line of (1), taking account of the factor of two in the modular argument.

Rogers' continued fraction is $R=q^{1/5}H/G=B/A$. By Duke's formulas,

$$
t=\left(\frac{\eta(z)}{\eta(5z)}\right)^6=R^{-5}-11-R^5,
\qquad
j=\frac{(1+228R^5+494R^{10}-228R^{15}+R^{20})^3}
{R^5(1-11R^5-R^{10})^5}.
$$

Substituting $t$ gives $j=(t^2+250t+3125)^3/t^5$. The four products partition the factors of $\prod_{n\ge1}(1-q^n)$ whose exponents are prime to $5$. Thus

$$
AB=q^{1/6}\prod_{n\ge1}\frac{1-q^{5n}}{1-q^n}=\frac{\eta(5z)}{\eta(z)}.
$$

Now $(AB)^6=t^{-1}$ proves (1). All these products converge locally uniformly without zeros on the upper half-plane since $|q|<1$.

On the positive interval,

$$
t=q^{-1}\prod_{n\ge1}(1+q^n+q^{2n}+q^{3n}+q^{4n})^{-6}
$$

decreases strictly from infinity to zero (even the first $N$ factors have limiting product $5^{-6N}$). The logarithmic derivative of $(t^2+250t+3125)^3/t^5$ has the sign of $t^2-500t-15625$ for $t>0$. The factorizations

$$
\begin{aligned}
(t^2+250t+3125)^3-1728t^5
  &=(t^2-500t-15625)^2(t^2+22t+125),\\
j-1728&=S(k)^2,\qquad
S(k)=\frac{4(1+k^2)(1-34k^2+k^4)}{k(1-k^2)^2}
\end{aligned} \tag{2}
$$

show that the minimum occurs exactly at $t=250+125\sqrt5$, corresponding to $k=3-2\sqrt2$. As $K$ increases strictly with $k$ and $K'$ decreases, $q$ increases strictly with $k$. This proves the root rule.

## Exact degree

We work in the field of meromorphic functions of $\tau$. By [Duke, Proposition 3](https://www.math.ucla.edu/~wdduke/preprints/bams4.pdf), the rational function $j(R)$ above exhibits $\mathbb C(R)/\mathbb C(j)$ as a Galois extension with group $A_5$. In contrast, $\mathbb C(k)/\mathbb C(j)$ has solvable normal closure. Indeed the transformations $\lambda\mapsto1-\lambda$ and $\lambda\mapsto1/\lambda$ generate six symmetries of the degree-six rational function $j(\lambda)$, giving Galois group $S_3$. The equation $\lambda(1+k)^2=4k$ is quadratic, so adjoining the roots of all its conjugates adds a multiquadratic extension. The intersection of this normal closure with $\mathbb C(R)$ is Galois over $\mathbb C(j)$ with group a solvable quotient of the simple nonabelian $A_5$, hence trivial. Linear disjointness gives

$$
[\mathbb C(k,R):\mathbb C(k)]=60.
$$

The last radical in (1) has degree six over $F=\mathbb C(k,R)$. In fact $t^2+22t+125=(R^{-5}+R^5)^2$, so by squaring and using (1) and (2),

$$
A^6=\frac{S(k)t^2 R^2}{(t^2-500t-15625)(1+R^{10})}. \tag{3}
$$

The sign follows from positivity near $q=0$, and this is an identity of meromorphic functions, with removable singularities on the indicated branch. In the local variable $u=q^{1/10}$ both $k\sim4u^5$ and $R\sim u^2$ have convergent series in integral powers of $u$ by their defining series and products. Thus all elements of $F$ have Laurent expansions in integral powers of $u$. Since $A=u^{-1/6}(1+O(u^{10}))$, the powers $1,A,\ldots,A^5$ have distinct orders modulo $\mathbb Z$ and are linearly independent over $F$. This gives $[F(A):F]=6$.

Finally

$$
A^{12}=\frac{1}{R(1-11R^5-R^{10})},\qquad
B^{12}=\frac{R^{11}}{1-11R^5-R^{10}} .
$$

Each right-hand side has rational map degree $11$ in $R$. For $X=A$ or $B$ the degree of $\mathbb C(R)$ over $\mathbb C(j,X^{12})$ therefore divides both $60$ and $11$. It is one. As $j\in\mathbb C(k)$, each $X$ individually recovers $R$ over $\mathbb C(k)$. Hence

$$
\mathbb C(k,A)=\mathbb C(k,B)=F(A),\qquad
[\mathbb C(k,A):\mathbb C(k)]=360 .
$$

## Why the nome factors cannot be absorbed into a power of $K$

For $n\ge1$ let $\gamma_n\tau=\tau/(1+4n\tau)$ and $w_n=1+4n\tau$. The theta transformations give

$$
k(\gamma_n\tau)=k(\tau),\qquad
D(\gamma_n\tau)=w_nD(\tau).
$$

More precisely, take the holomorphic logarithm $L=\log D$ real on the positive imaginary axis. Such a logarithm exists by Jacobi's product for $\theta_3$ and simple connectedness. Under $U\tau=-1/\tau$, the squares of $\theta_2$ and $\theta_4$ interchange with factor $-i\tau$, and $\theta_3^2$ gains the same factor. Translation by $-4n$ preserves all three squares. See [DLMF 20.7.27–33](https://dlmf.nist.gov/20.7#E27). Thus $L(U\tau)=L(\tau)+\operatorname{Log}(-i\tau)$ by evaluation at $i$, and $L(\tau-4n)=L(\tau)$ by the limit at infinity. Composing inversion, translation and inversion gives

$$
L(\gamma_n\tau)=L(\tau)+\operatorname{Log} w_n
$$

with the principal logarithm. The two factors $-i\tau$ and $-i(-1/\tau-4n)$ lie in the right half-plane, so the arguments add without a full turn.

Suppose one of the original functions equals $D^s$ times an algebraic function of $k$, even just on an open interval of positive nomes. Dividing by the corresponding algebraic function $A$ or $B$ shows that $q^a e^{-sL}$ is algebraic over $\mathbb C(k)$, where $a=1/60$ or $-11/60$. The polynomial relation extends by the identity theorem. Fix a generic $\tau$ at which its coefficients specialize to a nonzero polynomial. Since $k$ is unchanged by $\gamma_n$, the nonzero numbers

$$
b_n=\exp\left(\frac{\pi i a\tau}{w_n}-s\operatorname{Log}w_n\right)
$$

take only finitely many values. Their successive ratios tend to one and must eventually equal one. The successive differences of the displayed exponents tend to zero and must therefore eventually vanish. Multiplying those differences by $n$ and taking the limit gives $-s=0$, since $n(1/w_{n+1}-1/w_n)\to0$ and $n(\operatorname{Log}w_{n+1}-\operatorname{Log}w_n)\to1$. With $s=0$ the differences cannot vanish because $a\ne0$. This proves the claimed obstruction.

In fact both original functions are transcendental over $\mathbb C(k,K)$. Otherwise division by $A$ or $B$ would make $q^a$ algebraic over this field. Take a nonzero polynomial relation in $k,D,q^a$ and specialize $\tau$ as above so that the polynomial in the last two variables remains nonzero. Substituting $\gamma_n\tau$ and putting $x=1/w_n$ gives, after clearing powers of $x$, a nonzero polynomial $P(X,Y)$ with $P(x,e^{\pi i a\tau x})=0$ along a sequence tending to zero. This identity must hold for all complex $x$. Taking $\pi i a\tau x$ real and tending to positive infinity contradicts dominance of the term of highest exponential degree.

## Formal verification

The [Lean proof](../proofs/mo-181861.lean) takes the two classical continued fraction identities as hypotheses in their product form. It regroups the convergent products, proves the system (1), and bounds its number of solutions at any fixed modulus by $6\cdot10\cdot12=720$. It also proves that $G$ and $H$ each take infinitely many values at every attained modulus. For this last step Lean verifies the invariance of $k$ under the matrices above using the eta transformation, with $k=4\eta(\tau/2)^4\eta(2\tau)^8/\eta(\tau)^{12}$ from the Jacobi products. The exact degree, branch selection and stronger transcendence assertions are proved in writing.
