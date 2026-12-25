# Supplement to "Eighteen images from three point masses at three distances, and other exact counts and bounds for multiplane lenses"

File names refer to the data package. `verify.py` there re-proves every image listed for every lens.

## S1. Conventions

The notation is that of the main text. Plane $k$ holds $g_k$ point masses with weights $m_{k,l}>0$ at $p_{k,l}$, and $R_k(u)=\sum_l m_{k,l}/(u-p_{k,l})$, so that $a_j=\overline{R_j(x_j)}$. For planes at comoving distances $d_1<\dots<d_K$ in front of a source at $d_s$ (flat universe), $t_k=d_k/d_s$. Write $f(x)=x-\sum_j a_j-y$. Then $\det J=|f_x|^2-|f_{\bar x}|^2$. A point $x$ at which some $x_k$ equals a mass position is called an obstruction point; $f$ is not defined there.

## S2. The lenses (exact rational parameters)

The first five counts are exact: all images were found (S3). The others are lower bounds.

- **(1,2), 14 images (7 of each parity).** Front: 1 at 0. Back: 0.72 at 1.12; 0.28 at $0.04+0.72i$. $\beta=0.82$, $y=0.66+0.40i$. Smallest $|\det J|$ 0.1317, closest pair 0.0615. File `lens12_14images.json`.
- **(2,1), 14 images (7 of each parity).** Front: 1 at 0; 0.38 at $1.52-0.12i$. Back: 0.04 at 0.78. $\beta=0.82$, $y=0.70-0.14i$. Smallest $|\det J|$ 0.0955, closest pair 0.0788. File `lens21_14images.json`.
- **(1,1,1), 18 images (9 of each parity).** Weights 1, 683/500, 733/2000 at 0, 121/200, 149/250; $t=793/2000$, 63/125, 241/400; $y=1817/1000$. Smallest $|\det J|$ 0.1666, closest pair 0.054. File `lens111_18images.json`. A second lens with 18 images: weights 1, 1711/500, 111/400 at 0, 2929/2000, 2887/2000; $t=73/200$, 1009/2000, 309/500; $y=1381/400$; smallest $|\det J|$ 0.1243. File `lens111_18a.json`.
- **(1,3), 24 images (12 of each parity).** Front: 1/50 at 0. Back: 1/3 at 11/20, and 1/3 at each of $-11/40\pm(19/40)i$. $\beta=4/5$, $y=0$. Smallest $|\det J|$ 0.1391. File `lens13_24images.json`. Reversal (Proposition 1) gives a (3,1) lens with 24 images.
- **(1,4), 34 images (17 of each parity).** Front: 1/1000 at $81802031/10^8$. Back: $333333333/10^9$ at each of $6517071/(2\times10^7)\pm(56439491/10^8)i$ and at $-65170711/10^8$; 1/200 at 0. $\beta=99/100$, $y=0$. Smallest $|\det J|$ 0.0000228. File `lens14_34images.json`.
- **At least 38 images for (1,1,1,1), 30 for (1,2,1) and 50 for (1,3,1), and at least 44, 54 and 74 for (1,5), (1,6) and (1,8).** Equal numbers of each parity. The parameters are long rational numbers; they are in the files `lens1111.json`, `lens121.json`, `lens131.json`, `fam_g5.json`, `fam_g6.json`, `fam_g8.json`. The first three put a very light mass in front of one image of a lens above, similar to Lemma 2.

## S3. How the counts are proved

Several programs were used. Which one was applied to which lens is shown in the table. The first two are rigorous. They are separate algorithms but share the interval evaluation of the lens equation and the Krawczyk routine.

**Program A, algebraic (`exact.py`, function `count_exact`).** With $z=x$ and $w=\bar x$, clearing denominators gives a polynomial $P(z,w)$ with coefficients in $\mathbb{Q}(i)$, and the conjugate equation gives $Q(z,w)$. The resultant $T(z)$ of $P$ and $Q$ with respect to $w$ is computed exactly, and $M(z)=T(z)\,\overline{T}(z)$, with $\overline{T}$ the polynomial with conjugated coefficients, has rational coefficients. Every image is a root of $M$. All complex roots of $M$ are isolated rigorously. For each root ball one of two interval proofs is produced. Either $|f|>0$ on the ball, so there is no image in it (near an obstruction point the diverging term is bounded from below and the others from above). Or a Krawczyk test on a square that contains the ball and meets no other root ball proves that $f$ has exactly one zero in the square, with $\det J$ of fixed sign. If every root is decided, the number of images is the number of roots of the second kind.

**Program B, subdivision (`exact.py`, function `count_subdiv`).** A radius $R$ with $|f|>0$ for all $|x|\ge R$ is proved by magnitude bounds. The square of half-width $R$ is bisected. A box is discarded if interval evaluation proves $|f|>0$ on it, or if the Krawczyk enclosure computed on the box inflated 1.5 times misses the box. A box is accepted if the Krawczyk test proves exactly one zero in the inflated box. Zeros found twice are merged only when the refined enclosure of one lies inside the uniqueness box of the other. No algebra is used.

**Programs C and D (`verify50.py`, `recount.py`).** Newton iteration from many starting points (about 53,000 in C for the (1,2) lens, 300,000 in D), then refinement of every distinct limit at 50 and 40 digits. They are not rigorous. They share no code with A, B or each other.

**Program E, separate discs (`certs.py`, `ball.py`, `verify.py`).** Images are located by a search in high precision. Each is then proved in its own disc: if $Y$ is an invertible real-linear map, $\|Yf'-I\|\le\kappa<1$ on the disc of centre $c$ and radius $r$, and $|Yf(c)|+\kappa r<r$, then $x-Yf(x)$ is a contraction of the disc into itself. So $f$ has exactly one zero there, and it is nondegenerate. The discs are disjoint. This is rigorous and shares no code with A or B, but it gives a lower bound only.

**Results.**

| lens | A: images | A: roots of M | B: images | B: boxes | C, D | E |
|---|---|---|---|---|---|---|
| (1,2) | 14 | 29 | 14 | 28,201 | 14, 14 | 14 |
| (2,1) | 14 | 31 | 14 | 34,441 | 14, 14 | - |
| (1,1,1) | 18 | 21 | 18 | 1,947,069 | - | 18 |
| (1,3) | 24 | 25 | 24 | 61,853 | - | 24 |
| (1,4) | 34 | 42 | not finished | over 4,000,000 | - | 34 |
| (1,1,1,1) | - | - | - | - | - | 38 |
| (1,2,1) | - | - | - | - | - | 30 |
| (1,3,1) | - | - | - | - | - | 50 |
| (1,5), (1,6), (1,8) | - | - | - | - | - | 44, 54, 74 |

No root was left undecided in A. Program B was stopped at its limit for the (1,4) lens and proves nothing there. Two further Newton searches with separate code (`newton_count.py`, `recount_main.py`) also found 18, 24 and 34 images for (1,1,1), (1,3) and (1,4).

**Tests on known cases (A and B).** One plane with two masses, 5 images; Rhie's triangle, 10; (1,1), 6; the product construction for (2,2), 25; and the (2,2) lens of Jung (2026b), 31 (16 and 15 of the two parities). Program C also finds all 31 images of that lens. Program D, whose starting points cover a smaller region, finds only 18 of them, so its agreement elsewhere is weaker evidence.

For the 14-image and the 18-image lens the signed magnifications sum to 1, as expected when every finite algebraic solution is an image (Werner 2007; Mao, Witt and An 2014).

## S4. Reversing the light path

**Proposition 1.** *Every lens and source of type $(g_1,\dots,g_K)$ corresponds to a lens and source of type $(g_K,\dots,g_1)$ with the same number of images, and nondegenerate images correspond to nondegenerate images. In particular $N(g_1,\dots,g_K)=N(g_K,\dots,g_1)$.*

*Proof.* Use transverse comoving positions $X=d\times(\text{angle})$. A light path from the observer ($X_0=0$ at $d_0=0$) to the source ($X_{K+1}=X_s$ at $d_{K+1}=d_s$) is a broken line with corners $X_k$ at $d_k$. The lens equation is equivalent to the corner conditions

$$\frac{X_{k+1}-X_k}{d_{k+1}-d_k}-\frac{X_k-X_{k-1}}{d_k-d_{k-1}}=-\sum_l c_{k,l}\,\frac{X_k-X_{k,l}}{|X_k-X_{k,l}|^2},\qquad k=1,\dots,K, \tag{S.1}$$

with $X_{k,l}=d_k\,p_{k,l}$ and $c_{k,l}=m_{k,l}\,d_s d_k/(d_s-d_k)>0$. To see this, let $A_j$ be the sum on the right of (S.1) for plane $j$, without the minus sign. Adding up the slopes from the observer gives $X_k/d_k=x-\sum_{j<k}\frac{d_k-d_j}{d_k}A_j$, and $a_j=\frac{d_s-d_j}{d_s}A_j$ turns this into the lens equation.

The left side of (S.1) does not change when the order of the corners is reversed, because both slopes change sign and exchange places. Nor does (S.1) change under a common shift of all $X$. So the same broken lines solve the problem with distances $d'_j=d_s-d_{K+1-j}$, masses $c'_{j,l}=c_{K+1-j,l}$ at $X'_{j,l}=X_{K+1-j,l}-X_s$, the observer at 0 and the source at $-X_s$. This is a lens of type $(g_K,\dots,g_1)$.

The first $K-1$ equations of (S.1) determine $X_2,\dots,X_K$ in turn from $X_1$, each being linear in the new unknown with an invertible coefficient. So the Jacobian of the whole system (S.1) is singular exactly when $\det J=0$, and the same holds starting from the other end. Hence nondegeneracy is preserved. $\square$

A numerical check gave equal counts for 263 of 263 random lenses (`checks.log`).

## S5. Details for Theorem 4

**Persistence principle.** Let $F(v,s)$ take values in the plane, for $v$ in an open set of the plane and $0\le s<s_0$, and let $F$ and $\partial_vF$ be continuous in $(v,s)$. If $F(v_*,0)=0$ and $\partial_vF(v_*,0)$ is invertible, then for all small $s$ there is a zero $v(s)$ of $F(\cdot,s)$ with $\partial_vF$ invertible, and $v(s)\to v_*$. This is the implicit function theorem with a parameter.

### Proof of Lemma 1

**Case $g=2$.** Take masses $\tfrac12$ at $\pm\tfrac1{\sqrt2}$. Then
$$R=\frac{u}{u^2-\frac12},\qquad R'=-\frac{u^2+\frac12}{(u^2-\frac12)^2}.$$
The points $0,\ \pm\sqrt{3/2},\ \pm i/\sqrt2$ satisfy $\overline{R(u)}=u$. There $R'=-2,-2,0$ respectively, so all five are nondegenerate. Take $u_0=i/\sqrt2$. It is a simple zero of the numerator of $R'$, so $R''(u_0)\neq0$.

**Regular polygons.** The $3n+1$ images of this lens are due to Mao, Petters and Witt (1999), and the size at which $R'$ vanishes at an image, without the central mass, is given by Rhie (2003). Let $n\ge3$, $A>0$, and put masses $\tfrac1n$ at the $n$ roots of $u^n=A$. Then $R=u^{n-1}/(u^n-A)$. For $u=re^{i\theta}\ne0$ the image equation is equivalent to $uR(u)=|u|^2$, that is, with $E=e^{in\theta}$,
$$\frac{r^nE}{r^nE-A}=r^2\iff E\,(r^n-r^{n-2})=A .$$
So $E=\pm1$.

- For $E=1$ there is exactly one $r$, and $r>1$, because $r^n-r^{n-2}$ increases from $0$ to $\infty$ on $[1,\infty)$ and is $\le 0$ for $r\le1$.
- For $E=-1$ we need $h(r):=r^{n-2}-r^n=A$ with $0<r<1$. The function $h$ increases up to $r^2=\frac{n-2}n$ and then decreases to $0$ at $r=1$. So there are two solutions if $0<A<\max h$, one on each side of $r^2=\frac{n-2}n$.

Each pair $(r,E)$ gives $n$ values of $\theta$. This makes $3n$ images with $u\neq0$. To test nondegeneracy, put $q=u^n/(u^n-A)$, so that $uR=q$. Since $u\frac{d}{du}q=nq(1-q)$,
$$u^2R'=nq(1-q)-q .\tag{S.2}$$
At an image $q=r^2$, so $|R'|=|n-1-nr^2|$. This equals $1$ only for $r^2=1$ or $r^2=\frac{n-2}n$, and both are excluded. So all $3n$ images are nondegenerate.

**Case $g=3$.** Take $n=3$ and $0<A<\max h=\frac2{3\sqrt3}$. There are nine nondegenerate images with $u\ne0$. Here $R=u^2/(u^3-A)$, so $u_0=0$ is also an image, with $R'(0)=0$ and $R''(0)=-2/A\neq0$. The total is $10$.

**Case $g=n+1\ge4$.** Let $n=g-1\ge3$ and let $\varepsilon>0$ be small. Put
$$q_\varepsilon=\frac{(n-1)+\sqrt{(n-1)^2-4n\varepsilon}}{2n},\qquad r_\varepsilon^2=q_\varepsilon+\varepsilon,\qquad A_\varepsilon=r_\varepsilon^{\,n}\Big(\frac1{q_\varepsilon}-1\Big),$$
so that $nq_\varepsilon^2-(n-1)q_\varepsilon+\varepsilon=0$, $0<q_\varepsilon<1$ and $A_\varepsilon>0$. Take masses $\frac1n$ at the roots of $u^n=A_\varepsilon$ and one mass $\varepsilon$ at $0$. Then $uR=q+\varepsilon$ with $q=u^n/(u^n-A_\varepsilon)$.

*The special image.* Let $u_0=r_\varepsilon e^{i\pi/n}$. Then $u_0^n=-r_\varepsilon^n$, and
$$q(u_0)=\frac{r_\varepsilon^n}{r_\varepsilon^n+A_\varepsilon}=q_\varepsilon .$$
Hence $u_0R(u_0)=q_\varepsilon+\varepsilon=|u_0|^2$, so $u_0$ is an image. By (S.2), with the extra term $-\varepsilon$ from the central mass, $u_0^2R'(u_0)=nq_\varepsilon(1-q_\varepsilon)-q_\varepsilon-\varepsilon=0$. So $R'(u_0)=0$ exactly, and $u_0$ is nondegenerate.

*Outer images.* As $\varepsilon\to0$, $q_\varepsilon\to\frac{n-1}n$, $r_\varepsilon^2\to\frac{n-1}n$ and $A_\varepsilon\to A_0=h\big(\sqrt{(n-1)/n}\big)$. Since $\frac{n-1}n\ne\frac{n-2}n$, we have $0<A_0<\max h$. So the limiting polygon has $3n$ nondegenerate images with $u\ne0$. The function $R$ and its derivative depend continuously on $\varepsilon$ near each of them. By the persistence principle the $3n$ images persist, distinct, nondegenerate and bounded away from $0$. The point $u_0$ is one of them, since it converges to the limiting image $\sqrt{(n-1)/n}\,e^{i\pi/n}$ and the zero near a nondegenerate zero is unique.

*Second derivative.* At $\varepsilon=0$, (S.2) gives $R'=-u^{n-2}\dfrac{u^n+(n-1)A_0}{(u^n-A_0)^2}$. Its zero at the limit of $u_0$ is simple, so $R''\neq0$ there. By continuity $R''(u_0)\ne0$ for small $\varepsilon$.

*Inner images.* Put $\delta=\varepsilon^{(n-2)/2}$, which tends to $0$ for every $n\ge3$ (for $n=3$ it is $\varepsilon^{1/2}$). Write $u=\sqrt\varepsilon\,(1+\delta\sigma)e^{i\theta}$ with $\sigma$ bounded. The image equation $q+\varepsilon=|u|^2$ becomes, after division by $\varepsilon\delta$,
$$2\sigma+\delta\sigma^2=\frac{q}{\varepsilon\delta}=\frac{(1+\delta\sigma)^ne^{in\theta}}{\varepsilon^{n/2}(1+\delta\sigma)^ne^{in\theta}-A_\varepsilon},$$
because $u^n=\varepsilon\delta\,(1+\delta\sigma)^ne^{in\theta}$. Both sides and their $(\sigma,\theta)$-derivatives are continuous down to $\varepsilon=0$, where the equation is
$$2\sigma=-\frac{e^{in\theta}}{A_0}.$$
Its solutions are $\theta=k\pi/n$ $(k=0,\dots,2n-1)$, $\sigma=-(-1)^k/(2A_0)$. The Jacobian of $(\sigma,\theta)\mapsto2\sigma+e^{in\theta}/A_0$ there has columns $2$ (real) and $\pm in/A_0$ (imaginary), so it is invertible. By the persistence principle there are $2n$ distinct nondegenerate images at distance $\sqrt\varepsilon(1+o(1))$ from $0$. They are different from the outer ones.

The total is $3n+2n=5n=5g-5$. $\square$


### Lemma 2, step (iii), in full

*(iii) Images at distance of order $\sqrt\mu$.* Put $x=u_0+s\xi$ with $\xi=(1+s\rho)e^{i\theta}$. For $s>0$ the map $(\rho,\theta)\mapsto x$ is a local diffeomorphism. Here $a=s/\bar\xi$ and $x_2=u_0+s\zeta$ with $\zeta=\xi-\beta/\bar\xi$. Let $c=R''(u_0)/2\ne0$. Since $R(u_0)=\bar u_0$ and $R'(u_0)=0$, we have $R(u_0+h)=\bar u_0+ch^2+h^3k(h)$ with $k$ analytic near $0$. Also
$$\xi-\frac1{\bar\xi}=e^{i\theta}\Big(1+s\rho-\frac1{1+s\rho}\Big)=s\,e^{i\theta}\rho\Big(1+\frac1{1+s\rho}\Big).$$
Therefore
$$\frac{f}{\mu}=e^{i\theta}\rho\Big(1+\frac1{1+s\rho}\Big)-\bar c\,\bar\zeta^{\,2}-s\,\overline{\zeta^3k(s\zeta)} .$$
This is smooth in $(\rho,\theta,s)$ near $s=0$ for bounded $\rho$. At $s=0$, $\zeta=(1-\beta)e^{i\theta}$. So after division by $e^{i\theta}$ the limiting equation is
$$2\rho=\bar c\,(1-\beta)^2e^{-3i\theta}.$$
The right side is real for exactly six values of $\theta$ modulo $2\pi$, and each determines $\rho$. The right side has modulus $|c|(1-\beta)^2>0$. At a solution, the derivative of (left minus right) in $\rho$ is $2$ and in $\theta$ it is $3i$ times a nonzero real number. So all six solutions are nondegenerate, and by the persistence principle they persist.


### Order of the limits in Theorem 4

The parameters are fixed in the order $\varepsilon$, then $\beta$, then $\mu$. No uniformity between the steps is needed. For $g=1$ the hypothesis of Lemma 2 cannot hold, because $R'$ has no zero.

## S6. Three-plane lenses with two complete Einstein rings

Use the corner conditions (S.1) with the source at distance 1 and planes at $t_1$, $\frac12$ and $1-t_1$. Put $D_1=t_1$ and $D_2=\frac12-t_1$. Let the masses be at transverse positions $-b$, 0, 0, with strengths $c_1=c_3=e^2/(2D_1D_2)$ and $c_2$ for any $e>0$ and $c_2>0$, and the source at $b/(2D_2)$. Suppose a ray crosses the middle plane at $u$. Let $\xi$ and $\zeta$ be its offsets from the first and third mass. The corner conditions at planes 1 and 3 become the same equation,

$$\xi-\frac{e^2}{\bar\xi}=B,\qquad \zeta-\frac{e^2}{\bar\zeta}=B,\qquad B=b+2D_1u.$$

For $B\ne0$ it has two roots, both on the line through 0 and $B$, and their sum is $B$. (On the circle found below, $B\ne0$ everywhere for general $b$.) Let $\xi$ be one root and $\zeta$ the other. Then the bend needed in the middle plane is

$$\frac{\xi+\zeta-b-2u}{D_2}=-\frac{2(1-D_1)}{D_2}\,u,$$

and the middle mass, which bends by $-c_2/\bar u$, supplies it for every $u$ with $|u|^2=c_2D_2/(2-2D_1)$. So a whole circle of rays reaches the source. Exchanging the two roots gives a second circle. The identity was also checked numerically at 400 random parameter sets.

A general small change of the parameters breaks such rings into separate images. The 18-image lenses were found by searches that started from these lenses.

## S7. Composition (Theorem 5)

*Proof.* Put $\tau_k=1/t_k-1$, so $\tau_1>\dots>\tau_K>0$ and $\beta_{jk}=1-\tau_k/\tau_j$. Any decreasing positive sequence is allowed, and multiplying all $\tau$ of one lens by $\lambda>0$ does not change its $\beta$. Let lens $\mathcal A$ with source $y_A$ have $M$ nondegenerate images, and lens $\mathcal B$ with source $y_B$ have $M'$ nondegenerate images $w_i$. Write $\varphi_A(x)=x-\sum_ja_j$ for the lens map of $\mathcal A$.

Shrink $\mathcal B$ around the source of $\mathcal A$: positions $p\mapsto y_A+\delta(p-y_B)$, masses $m\mapsto\delta^2m$, source $y_A$. By scaling of (1), this lens, with map $\varphi_{B,\delta}$, has the nondegenerate images $y_A+\delta(w_i-y_B)$. For small $\delta$ each of these points has at least $M$ preimages under $\varphi_A$ with invertible derivative, one near each image of $\mathcal A$. Fix such a $\delta$. By the chain rule $\varphi_{B,\delta}\circ\varphi_A(x)=y_A$ has at least $MM'$ distinct nondegenerate solutions.

Now put the planes of $\mathcal A$ at $\tau^A_j$ and those of $\mathcal B$ at $\lambda\tau^B_k$, with $\lambda>0$ small. In a plane of $\mathcal B$ the ray is at
$$x-\sum_{j}\Big(1-\lambda\frac{\tau^B_k}{\tau^A_j}\Big)a^A_j-\sum_{j<k}\beta^B_{jk}a^B_j ,$$
which for $\lambda\to0$ tends to the position in $\mathcal B$ of a ray with first position $\varphi_A(x)$. So the lens map of the combined lens tends, with first derivatives, to $\varphi_{B,\delta}\circ\varphi_A$ near the $MM'$ solutions. By the persistence principle they persist for small $\lambda$. $\square$


As a test, two 18-image lenses were combined in this way. The six-plane lens has 324 images that were each proved in a separate disc.

## S8. Upper bounds

**Theorem 1.** Besides Proposition 1, the proof uses only Bézout's theorem on the product of two spheres and the fact that the intersection multiplicity of two curves at a point is at least the product of their orders there. `bound_1g.py` confirms its steps with all parameters symbolic for $g=1,2,3$: the degrees, the restrictions to $z=\infty$, and the lowest-order parts $(w-s)\prod_l(-\bar p_l)$ of $P$ and $-\bar y\,(w-\beta s)^g$ of $Q$. For random rational lenses the exact resultant has degree 7 for $g=1$ and 16 for $g=2$, with a root of multiplicity 1 and 2 at $z=0$. That leaves 6 and 14 simple roots. For the 14-image lens the 14 remaining roots are simple and coincide with the 14 images.

**Images are simple zeros.** At an image, $P$ and $Q$ are the lens equation and its conjugate multiplied by nonzero factors. So the Jacobian of $(P,Q)$ in $(z,w)$ is a nonzero multiple of $\det J$, and a nondegenerate image is an isolated, simple zero of the complex system.

**Three planes.** The mixed volume 18 of the system (2) was computed exactly, with a generic integer lifting and rational arithmetic, for (2) and for an equivalent system built from the corner conditions (`mixvol_eq1.py`, `mixvol.py`). The same code gives 2 for one mass and 6 for (1,1). A separate program based on inclusion and exclusion over Minkowski sums (`mixedvol.py`) gives 18 as well, and 6, 14, 26 and 33 for (1,1), (1,2), (1,3) and (2,2). In (2), the equations for $k=2,3$ and their conjugates give $u_2,v_2,u_3,v_3$ in turn from $(u_1,v_1)$. So the complex Jacobian at an image is, up to a nonzero factor, $\det J$, and a nondegenerate image is a simple solution. Special or vanishing coefficients do no harm, because simple solutions persist when the coefficients are moved slightly to generic values.

## S9. Search

The 14-image lenses came from random climbs on the number of images and then on the smallest distance from reality, $|w-\bar z|$, among the complex solutions that are not images: 87 climbs for (1,2), of which 2 reached 14 and 37 stopped at 12. The same climbs from random or composed lenses reached only 16 for (1,1,1) and 22 for (1,3). The 18-image lenses were found from the two-ring lenses of S6, and the 24-image lens from a light mass in front of a triangle. This shows how little a failed search proves.

Random lenses rarely have many images: of 14,111 random (1,2) lenses, 2 had 12 images and none had 14; of 2,565 random (1,1,1) lenses, 18 had 12 and none had more. These counts come from a fast floating-point solver, which sometimes fails: 11 of the 14,111 counts were odd, which is impossible, and 2,433 further samples were rejected.

About 40 minutes of random walks that started from a light mass in front of a triangle reached 24 several times and never 26.
