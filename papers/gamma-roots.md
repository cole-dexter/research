# Solving a gamma quotient equation and explaining its root curves

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note, its computations and its Lean proofs.

[The question by user824530](https://mathoverflow.net/questions/388583) asks how to solve a gamma equation analytically and why computed solutions seem to trace curves. For even $N$, a single polynomial suffices. For odd $N$ the answer depends on a resonance. We give a convergent construction for every $N$, locate **all** sufficiently distant solutions in the nonresonant odd case, and describe the two scales of the even case. In the two examples there are exactly 30 and 45 solutions. One solution in each is far outside the main group.

**Credit and scope.** Left to Solve desk note 829412 by @davidNbreslauer reported the entire residual and even polynomial results and described a contour approach and two odd-case root strings. We credit those observations. The [Lean proof](../proofs/mo-388583.lean) establishes the Taylor polynomial criterion for every positive $N$, the even polynomial equivalence, degree and leading coefficient under the [stated domain restrictions](../statements/mo-388583.lean). The asymptotic classification, limiting laws and error bounds below are written arguments. The sample disks have a separate exact arithmetic check.

## An analytic construction for every shift

Put $z=\gamma$, $d=ic/a$, $e=(1-b)/a$, $f=-b/a$, $h=N/2$, $x=1-z-d$, $y=1-z+d$ and
$$
A=(z-f-d/2)(z-e-d/2)^N,\qquad B=(z-f+d/2)(z-e+d/2)^N.
$$
We need $a\ne0$. Keep only **admissible** points, meaning $B\ne0$ and none of $x,y,x+h,y+h$ belongs to $\{0,-1,-2,\ldots\}$. Then the equation is
$$
G(z)=\frac{\Gamma(x)\Gamma(y+h)}{\Gamma(y)\Gamma(x+h)}=A/B.
$$
If $d=0$ every admissible point works. In all cases form the entire function
$$
F(z)=B\,g(y)g(x+h)-A\,g(x)g(y+h),\qquad g(v)=1/\Gamma(v).
$$
Its admissible zeros solve the equation by cross multiplication and the absence of gamma zeros. The coefficients of the following polynomials can be evaluated via the [reciprocal gamma product](https://dlmf.nist.gov/5.8#E2), also at a pole of a gamma factor.
$$
T_j(w)=\sum_{k=0}^{j-1}\frac{F^{(k)}(0)}{k!}w^k.
$$
An admissible $z$ solves the equation **if and only if** every disk about $z$ contains a root of $T_j$ for every sufficiently large $j$. The threshold may depend on the disk. This is a limit formula using polynomial roots. It does not require a starting guess near a simple root.

Indeed $T_j$ converges to $F$ uniformly on each closed disk. If $F(z)\ne0$, it stays bounded away from zero on some disk and so do the long truncations. If $F(z)=0$ and $F$ is not identically zero, take a smaller circle free of zeros. On the circle $|T_j|$ eventually has a positive lower bound, whereas $T_j(z)\to0$. In the absence of zeros inside, the maximum modulus principle applied to $1/T_j$ gives a contradiction. For $F$ identically zero the result is immediate.

For multiplicity counts choose $0<r<R$ and an upper bound $M_R$ on $|F|$ for $|w|=R$. Cauchy's estimate bounds the error on $|w|\le r$ by $M_R(r/R)^j/(1-r/R)$. On any contour inside this disk where $|T_j|$ exceeds the bound, Rouché's theorem transfers the count to $F$. Pole exclusions must still be made. One explicit bound for $|g(v)|$ on $|v|\le s$ is
$$
s\exp\left(|\gamma_E|s+s^2/K\right)
\prod_{k=1}^K\left((1+s/k)\exp(s/k)\right),\qquad K>2s,
$$
where $\gamma_E$ is Euler's constant. Indeed $|\log(1+u)-u|\le |u|^2$ for $|u|<1/2$ in the product tail. For an affine argument $v=c_0-w$ take $s=R+|c_0|$. Applying the triangle inequality to the remaining factors gives an elementary bound for $M_R$.

## Odd shifts and distant roots

For $2d=q$ a positive integer, the recurrence gives $G=(x+h)_q/(x)_q$, where $(v)_q=\prod_{j=0}^{q-1}(v+j)$. For $2d=-q$ with $q>0$, use $G=(y)_q/(y+h)_q$. Clear these denominators with $B$ and filter the resulting polynomial roots. For any fixed $N$ and nonzero $d$, along the negative real axis the [gamma quotient expansion](https://dlmf.nist.gov/5.11#E13) gives
$$
G(z)=1-Nd/z+O(z^{-2}),\qquad A/B=1-(N+1)d/z+O(z^{-2}).
$$
The difference has leading term $d/z$, so neither the cleared polynomial in the resonant case nor the entire residual for general nonzero $d$ vanishes identically. The same estimate holds uniformly away from any fixed sector about the positive real axis. For the gamma expansion one can group $\Gamma(y+h)/\Gamma(y)$ and $\Gamma(x)/\Gamma(x+h)$. The first correction factors cancel to order $1/z$ and $(y/x)^h=1-Nd/z+O(z^{-2})$.

Suppose now $N$ is odd and $2d\notin\mathbb Z$. Put $S=\sin(2\pi d)$ and $C=2S/d$. There are two sequences of simple roots, indexed by $\sigma=\pm1$ and all sufficiently large integers $k$, with
$$
z_{k,\sigma}=k+\frac{\sigma i}{2\pi}\log(-2\sigma i C k)+O(\log k/k).
$$
They exhaust the roots outside a bounded set. A fixed argument for each nonzero constant in the logarithm specifies the indexing.

To prove this, in $|\arg z|<\pi/4$ for large $|z|$ the [reflection formula](https://dlmf.nist.gov/5.5#E3) gives
$$
G=K\frac{\sin(2\pi z)-S}{\sin(2\pi z)+S},\qquad
K=\frac{\Gamma(z-d)\Gamma(z+d-h)}{\Gamma(z+d)\Gamma(z-d-h)}
 =1-Nd/z+O(z^{-2}).
$$
Here $K$ is holomorphic and nonvanishing, and the expansion follows by grouping the quotients with shift $-h$. Hence the root equation is
$$
\sin(2\pi z)=D(z):=S\frac{K+A/B}{K-A/B}=Cz+O(1).
$$
For large $|z|$ every solution avoids both levels $\pm S$, so avoids the excluded gamma progressions. The estimate outside this sector already rules out all other distant roots.

The magnitude of the sine forces $|\Im z|=(\log|z|)/(2\pi)+O(1)$. Taking $\sigma$ as the sign of $\Im z$ gives
$$
e^{-2\pi i\sigma z}=-2\sigma i Cz+O(1).
$$
Taking logarithms with the indicated branch near the positive ray times $-2\sigma i C$ yields $z=k+O(\log|z|)$ for an integer $k$ and then the displayed location estimate by substituting $k$ for $z$ inside the logarithm. Conversely, near each predicted center $u=k+\sigma i\log(-2\sigma i Ck)/(2\pi)$ compare
$$
e^{-2\pi i\sigma z}-e^{2\pi i\sigma z}+2\sigma i D(z)
\quad\text{with}\quad e^{-2\pi i\sigma z}+2\sigma i Ck .
$$
On $|z-u|=L\log k/k$ the second expression has magnitude asymptotic to $4\pi |C|L\log k$ uniformly. The difference is $O(\log k)$ with a bound independent of fixed $L$ once the radius is below one. Take $L$ large enough for dominance and to contain every root from the preceding estimate. Rouché gives one simple root per disk. The disks are eventually disjoint.

## Why the roots trace arcs

The plots in [MathOverflow 388583](https://mathoverflow.net/questions/388583) show part of a larger pattern. For fixed parameters and large even $N$, about two thirds of the polynomial roots follow an explicit curve at bounded distances. About one third spread along the positive real axis on the scale $N/2$. A single distant root grows quadratically.

Put $z=\gamma$, $N=2m$, and assume $a c\ne 0$. Write
$$
d=\frac{ic}{a},\qquad e=\frac{1-b}{a},\qquad f=-\frac ba,\qquad
L_m(z,d)=\prod_{j=1}^m(z-j-d),\qquad
R_m(z,d)=(z-f-d/2)(z-e-d/2)^{2m}.
$$
The gamma recurrence reduces the equation to $P_m(z)=0$, where
$$
P_m(z)=L_m(z,d)R_m(z,-d)-L_m(z,-d)R_m(z,d).
$$
The two monic leading terms cancel, leaving coefficient $d$ in degree $3m$. For the equation as written we must exclude
$$
z=e-d/2,\quad z=f-d/2,\quad z=j\pm d\quad(j=1,2,\ldots).
$$
These are precisely the rational denominator zeros and the gamma poles, including poles of the shifted arguments. If $c=0$ and $a\ne0$, every point in the original domain solves the equation. The formula in the question is undefined for $a=0$.

## Two limiting distributions

Let $\nu$ be the law of $e+i d T$, where $T$ has density $2/(\pi(1+4t^2))$ on the real line. This is a Cauchy distribution along the perpendicular bisector of $e-d/2$ and $e+d/2$. Write $U$ for uniform probability measure on $[0,1]$. On the Riemann sphere, counting polynomial roots with multiplicity, we have the weak limits
$$
\frac1{3m}\sum_{P_m(z)=0}\delta_z
  \ \longrightarrow\ \frac23\nu+\frac13\delta_\infty,\qquad
\frac1{3m}\sum_{P_m(z)=0}\delta_{z/m}
  \ \longrightarrow\ \frac23\delta_0+\frac13 U .
$$

If $2d\notin\mathbb Z$, these limits also hold for the distinct admissible roots, and their number is $3m-o(m)$. If $2d\in\mathbb Z$, there are $2m+o(m)$ distinct admissible roots. With their own normalization their limits are $\nu$ and $\delta_0$. The missing mass in this case comes from a common factor at excluded gamma poles.

### Locating simple roots

We will use the following observation twice. Suppose $J$ is a compact interval inside $(0,1)$ and on a fixed complex neighborhood of $J$ an equation takes the form
$$
\exp(2\pi i k s)=\exp(H_k(s)),\qquad
H_k=O(\log k),\qquad H_k'=O(1)
$$
with $H_k$ holomorphic. For every integer $j$ with $s_j=j/k\in J$, the equation has a simple root
$$
s=s_j+\frac{H_k(s_j)}{2\pi i k}+O\!\left(\frac{\log k}{k^2}\right).
$$
Indeed, solve $2\pi i k(s-s_j)=H_k(s)$. On a circle about $s_j$ of radius $C\log k/k$ with $C$ sufficiently large, the linear term dominates. Rouché's theorem gives exactly one zero with multiplicity. The derivative bound gives the displayed error. Different indices give distinct roots since the logarithmic equations differ by nonzero multiples of $2\pi i$. Passing back to exponentials preserves simplicity.

### The bounded roots

Set
$$
w(z)=\frac{z-e-d/2}{z-e+d/2},\qquad
Z(s)=e+\frac{id}{2}\cot(\pi s).
$$
Then $w(Z(s))=\exp(2\pi i s)$. On the strip $0<\Re s<1$ the map $Z$ is injective with nonvanishing derivative. For $z=Z(s)$ the root equation becomes
$$
\exp(4\pi i m s)=\frac{L_m(z,d)}{L_m(z,-d)}\frac{z-f+d/2}{z-f-d/2}.
$$
Take a compact interval $J\subset(0,1)$ on which $Z$ avoids $j\pm d$ for positive integers $j$ and the four points $e\pm d/2,f\pm d/2$. The exceptional parameters are locally finite in $(0,1)$. On a small simply connected complex neighborhood of $J$, the right hand side is
$$
m^{2d}G(s)(1+O(m^{-1})),\qquad
G(s)=\frac{\Gamma(1-Z(s)-d)}{\Gamma(1-Z(s)+d)}
      \frac{Z(s)-f+d/2}{Z(s)-f-d/2}.
$$
Indeed, the additional gamma quotient is $\Gamma(m+1-z+d)/\Gamma(m+1-z-d)$. Here and below we use the [Stirling expansion](https://dlmf.nist.gov/5.11#E1) for bounded shifts in a sector away from the negative real axis. The error is uniform on a slightly larger neighborhood, so its derivative has the same bound on the smaller one by Cauchy's estimate.

Choose a holomorphic logarithm of $G$ there. The preceding observation applies with $k=2m$ and
$$
H_{2m}=2d\log m+\log G+O(m^{-1}).
$$
Thus each grid point in $J$ gives a distinct simple admissible root approaching $Z(j/(2m))$ uniformly. This identifies the distribution, since $Z$ sends a uniform point of $(0,1)$ to the law $\nu$.

It also explains the bending visible at finite $m$. At these roots, with $s_j=j/(2m)$,
$$
\log|w(z)|=\frac{\Re d\,\log m}{m}
     +\frac{\log|G(s_j)|}{2m}
     + O\!\left(\frac{\log m}{m^2}\right).
$$
A level set $|w|=\rho$ is an Apollonius circle when $\rho\ne1$ and the bisector when $\rho=1$. The second term varies along the arc. The roots need not lie on a single circle.

### The roots on the scale of $m$

First suppose $2d\notin\mathbb Z$. Set $t=z/m$ and work on a small complex neighborhood of any compact interval inside $(0,1)$. The [gamma reflection formula](https://dlmf.nist.gov/5.5#E3) transforms the polynomial equation into
$$
E_m(t)\sin\pi(z-d)-\sin\pi(z+d)=0,\qquad
E_m(t)=
\frac{\Gamma(z-d)\Gamma(m+1-z+d)}
{\Gamma(z+d)\Gamma(m+1-z-d)}
\frac{R_m(z,-d)}{R_m(z,d)} .
$$
This follows by writing $L_m(z,d)=\Gamma(z-d)/\Gamma(z-m-d)$ and reflecting the reciprocal gamma factor. For large $m$ the factors removed are holomorphic and nonvanishing throughout the neighborhood. The two sines have no common zero, so any root there avoids the excluded progressions.

Stirling's expansion and the elementary expansion of the rational powers give
$$
E_m(t)=E(t)(1+O(m^{-1})),\qquad
E(t)=\exp\!\left(2d\left(\log(1-t)-\log t+\frac1t\right)\right).
$$
Use the logarithms real on the interval. Define
$$
A_m=E_m e^{-\pi i d}-e^{\pi i d},\qquad
B_m=E_m e^{\pi i d}-e^{-\pi i d}
$$
and let $A,B$ be their limits. Since $E$ is nonconstant, the zeros of $A$ and $B$ are isolated. Choose a compact subinterval avoiding them. There the equation is
$$
\exp(2\pi i m t)=B_m(t)/A_m(t).
$$
A holomorphic logarithm on a small simply connected neighborhood is $\log(B/A)+O(1/m)$ with bounded derivative. Applying the observation with $k=m$ gives one distinct simple admissible root per grid point, now with the sharper estimate
$$
z=j+\frac1{2\pi i}\log\frac{B(j/m)}{A(j/m)}+O(m^{-1}).
$$
Here the logarithm stays bounded, giving an $O(1/m)$ displacement in $t$ before the derivative estimate is applied.

If $2d$ is an integer, the two products $L_m(z,\pm d)$ have $m-|2d|$ common simple factors for $m>|2d|$. Their roots are inadmissible. After division of their locations by $m$ these points form a grid converging in distribution to $U$, and on the original scale their distribution tends to $\delta_\infty$.

### Counting the roots

In each construction take finitely many disjoint closed intervals of total length greater than $1-\epsilon$, with positive separation, avoiding the locally finite exceptional sets. The roots from the first construction remain bounded, while those from the second have size comparable to $m$. The resonant common factors also avoid the first construction. The two lists account for at least $3m(1-\epsilon)-O(1)$ roots. The degree therefore bounds the missing contribution against any bounded continuous test function. Riemann sums on the chosen intervals followed by $\epsilon\downarrow0$ prove both weak limits and the assertions about admissible roots.

## One distant root

For a sufficiently large fixed $C$ and all large $m$, exactly one polynomial root satisfies $|z|>Cm$. It is simple and equals
$$
z=m^2+(5/3-2e)m+O(1).
$$
This is a statement about the polynomial. In special cases the domain exclusions still apply.

To see this, take the logarithm $H$ of $L_m(z,d)R_m(z,-d)/(L_m(z,-d)R_m(z,d))$ tending to zero at infinity. Use the logarithms of the individual linear factors after dividing them by $z$. For $|z|\ge Cm$, pairing factors with opposite shifts bounds $|H|$ by $O(m/|z|)$, so choosing $C$ large ensures that the root condition is precisely $H=0$. Expansion gives
$$
\frac{z^2H}{d}
=z-m^2+(2e-1)m+f-\frac{2m^3}{3z}
 +O\!\left(\frac{m^2}{|z|}+\frac{m^4}{|z|^2}\right).
$$
Indeed the coefficients of $z^{-1}$ and $z^{-2}$ in $H/d$ are $1$ and $-m(m+1)+2me+f$. The third is $-2\sum_{j=1}^m j^2+O(m)$. For powers $k\ge4$ the paired difference $(j+d)^k-(j-d)^k$ has modulus at most $2|d|k(j+|d|)^{k-1}$, giving the indicated geometric tail.

For $C$ large the difference from $z-m^2$ has modulus less than $m^2/2$ on the whole region. Thus all such roots lie in $|z-m^2|<m^2/2$, where Rouché's theorem gives just one. The expansion there gives $z=m^2+O(m)$, and substitution back gives the claimed linear correction.

## The two examples

For $N=20$, $a=1.53-0.02i$, $b=0.098-0.3i$, $c=-0.3+2i$, the bisector is approximately
$$
0.58688+0.20375i+(0.21313-1.30440i)\mathbb R .
$$
For $N=30$, $a=1.5+2i$, $b=-0.5+0.3i$, $c=-3-2i$, it is exactly
$$
0.264-0.552i+(1.36-0.48i)\mathbb R .
$$
Both are nonresonant. The first direction is nearly vertical and the second slopes gently down to the right. The leading radius ratios $m^{\Re d/m}$ are about $0.741$ and $0.917$. The varying correction involving $G$ matters at these small values of $m$.

Here are selected roots. Each displayed center encloses exactly one admissible simple root within radius $10^{-6}$. The last row illustrates the distant root and explains why a restricted window misses part of the solution set.

| $N=20$ | $N=30$ |
|---|---|
| $0.46148397+0.07510227i$ | $-0.16608265-0.44330132i$ |
| $0.44478564-0.40083605i$ | $0.00784628-0.50096723i$ |
| $0.36505202+0.57215854i$ | $0.81001722-0.85580455i$ |
| $5.30513219+0.21181907i$ | $5.16144618+1.11718575i$ |
| $106.18826695-3.96580221i$ | $242.71551776+16.12977790i$ |

The [certificate](../computations/gamma_disks.py) specifies all 75 centers to 17 places with radius $10^{-15}$. Each of the ten smaller disks corresponding to the table lies inside its displayed disk of radius $10^{-6}$. The computation checks disjointness, all forbidden progressions and the rational denominator exclusions. It expands $P_m(u+10^{-15}X)=\sum b_j X^j$ up to a common integer multiplier at each exact center $u$ and tests
$$
M(b_1)>2\sum_{j\ne1} M(b_j),\qquad M(v)=|\Re v|+|\Im v|.
$$
Because $M(v)/2\le |v|\le M(v)$, the linear term dominates on the unit circle. Rouché gives a single simple zero in each disk. The degree proves exhaustiveness.
