# Two failures at the modular orbit of i

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and its Lean proof.

[Tito Piezas III’s MathOverflow question 478904](https://mathoverflow.net/questions/478904) asks if two collections of hypergeometric identities hold for the specified imaginary quadratic arguments. **Both conjectures fail as stated.** In each case the first formula suffices. First apply the nonzero-denominator proviso separately to each formula. A second argument below treats simultaneous regularity of the four parameters. The first calculation uses $d=1$ and the two points

$$
z_0=i,\qquad z_1=\frac{1+i}{2}.
$$

## The same argument of the series

Use the conventions of the question,

$$
j(z)=\left(\frac{E_4(z)}{\eta(z)^8}\right)^3,\qquad
\alpha(z)=\frac{1-\sqrt{1-1728/j(z)}}2,\qquad
F(x)={}_2F_1(1/6,5/6;1;x).
$$

The inversion $z\mapsto -1/z$ fixes $i$. By weight six, $E_6(i)=i^6 E_6(i)=-E_6(i)$, so $E_6(i)=0$. The matrix

$$
\gamma=\begin{pmatrix}1&0\\1&1\end{pmatrix}
$$

takes $i$ to $i/(1+i)=z_1$. Consequently $E_6(z_1)=0$ too, while $E_4(z_1)=(1+i)^4 E_4(i)=-4E_4(i)$. The identity

$$
E_4^3-E_6^2=1728\Delta,\qquad \Delta=\eta^{24}
$$

and nonvanishing of $\Delta$ on the upper half-plane give $j(z_0)=j(z_1)=1728$. In particular $E_4(i)\ne0$. We have $\alpha(z_0)=\alpha(z_1)=1/2$. The square root is evaluated at zero, so changing its sign cannot affect the argument.

The defining series at this point is

$$
F(1/2)=\sum_{n\ge0}\frac{(1/6)_n(5/6)_n}{(n!)^2}\,2^{-n}.
$$

For $0\le a\le1$, each factor of $(a)_n$ is bounded by the corresponding factor of $n!$. The series therefore converges by comparison with a geometric series, and its nonnegative terms start at one.

## Conjecture 1, Part A

The proposed level-one formula would give

$$
E_4(z)^3=F(\alpha(z))^{12}
$$

after clearing the same nonzero denominator $\eta(z)^{24}$. The right side is identical at the two points. The left side changes by the factor $(-4)^3=-64$ and is nonzero. No single-valued choice of $F$ can satisfy the formula at both points.

For the ordinary Gauss series we can also identify a failing point directly. The product $\Delta(i)=e^{-2\pi}\prod_{m\ge1}(1-e^{-2\pi m})^{24}$ is positive. Thus $E_4(z_1)^3=-64\cdot1728\Delta(i)<0$, whereas $F(1/2)^{12}>0$.

## Conjecture 2

At $z_1$ the first identity would imply

$$
1=\left(\frac{F(1/2)}{F(1/2)}\right)^2=-z_1^2=-\frac i2.
$$

The denominator is strictly positive by the series estimate. This is an explicit contradiction.

## If the exclusions apply across all four levels

There is a domain issue worth making explicit. The checked proof applies each formula wherever its own denominators are nonzero. But at $z_1$, since $2z_1=1+i$ and $\Delta(z_1)=-64\Delta(i)$, we have $(\eta(z_1)/\eta(2z_1))^{24}=-64$. Thus the separate level-two definition of $\alpha_2$ has zero denominator. If the post intends all four levels to be simultaneously regular, we can instead use the following **written counterexample**.

Take $z=(1+i\sqrt2)/2$, corresponding to $d=2$. Write $q=e^{2\pi i z}=-r$ with $1/90<r=e^{-\pi\sqrt2}<1/80$. These loose bounds follow from $4.4<\pi\sqrt2<4.46$ and the exponential series. We first show $0<j(z)<1728$.

The Lambert series give

$$
E_4=1+240\sum_{m\ge1}\frac{m^3 q^m}{1-q^m},
\qquad
E_6=1-504\sum_{m\ge1}\frac{m^5 q^m}{1-q^m}.
$$

For $p=3,5$ the absolute value of the sum from $m=2$ on is bounded by

$$
T_p=\frac{80}{79}\frac{2^p}{80^2}
\left(1-\frac{(3/2)^p}{80}\right)^{-1},
$$

by the geometric ratio bound on $m^pr^m$. Hence $E_4<1-240/91+240T_3<0$ and $E_6>1+504/91-504T_5>0$. The formula $j=1728 E_4^3/(E_4^3-E_6^2)$ proves the claim. Thus $\alpha(z)$ is nonreal with real part $1/2$, for either choice of square root.

For $m=2,3,4$ put $p=24/(m-1)$. Canceling multiples of $m$ in the product for eta gives

$$
(\eta(z)/\eta(mz))^p=-r^{-1}\prod_{m\nmid h,\ h\ge1}(1-(-r)^h)^p .
$$

Keeping only the even factors for a lower bound, the absolute value is at least $r^{-1}(1-r^2/(1-r^2))^{24}>64$, using $\prod(1-u_h)\ge 1-\sum u_h$ for $0\le u_h\le1$. Therefore adding 64, 27 and 16 respectively never gives zero. The three parameters are strictly negative, so the corresponding Gauss functions in the denominators are positive by Euler's integral.

The alternate definitions of levels two and three in the question also have nonzero denominators. In their ratios $(\eta(z/m)/\eta(mz))^h$ the pairs $(m,h)$ are $(2,8)$ and $(3,3)$. The leading factor has argument $-\pi/m$. The denominator product for $\eta(mz)$ is real positive after removing its leading factor. With $R=r^{1/m}$ the correction in argument from the numerator product is bounded by $hR/(1-R)^2$, by summing the absolute logarithm series of the factors. Since $R<0.12$ or $R<0.24$ respectively, this is smaller than $\pi-\pi/m$. The two ratios therefore cannot be negative real.

For $\alpha=\alpha(z)$, [Euler's integral](https://dlmf.nist.gov/15.6#E1) expresses the ordinary Gauss function $F(\alpha)$ as a positive constant times

$$
\int_0^1 u^{-1/6}(1-u)^{-5/6}(1-\alpha u)^{-1/6}\,du .
$$

For $0<u<1$ the last factor has argument strictly between $0$ and $\pi/12$ if $\operatorname{Im}\alpha>0$, and between $-\pi/12$ and $0$ otherwise. This follows from $\operatorname{Re}(1-\alpha u)>0$. The whole integral is in the same open sector by positivity of the other factors. Thus $F(\alpha)^{12}$ is nonreal, whereas $E_4(z)^3$ is real. This refutes the first identity. Also $1-\alpha=\bar\alpha$ and the integral respects conjugation, so the squared quotient in the second identity has modulus one, while $|-z^2|=3/4$. This refutes the second identity as well.

## What the proof covers

The [Lean statement](../proofs/mo-478904.statement.lean) and [solution](../proofs/mo-478904.lean) establish the modular evaluations, the obstruction at the pair of points for Conjecture 1, the explicit counterexample for Conjecture 2, and the required facts about the Gauss series. The product argument identifying $z_1$ individually for Conjecture 1 is an additional written observation. The remaining higher-level identities may be studied separately.
