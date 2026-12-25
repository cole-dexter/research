# Eighteen images from three point masses at three distances, and other exact counts and bounds for multiplane lenses

Cole Dexter
Independent researcher
cole@co-dex.io

## Abstract

Point masses at different distances from the observer can split one point source into many images. How many are possible is known only in a few cases. I determine two new ones. Three masses at three different distances can make 18 images and no more (the best public example had 14). One mass in one plane and two in another can make 14 and no more (previous best 12). The upper bounds are those of an anonymous preprint of October 2026 and of An (2026); I prove them again: for one mass in front of $g$ masses by elementary means, and for three planes by Bernstein's theorem and a computed mixed volume. I also prove that one mass in front of $g$ masses, or behind them, can make at least $10g-6$ images for every $g\ge2$, where the earlier general construction gives $10g-10$. For $g=3$ this gives 24 images, a number Besevic (2026) already reached with an explicit lens; the maximum there is 24 or 26, because the number is always even. Placing such lenses one behind another shows that $K$ masses in $K$ planes can make a number of images that grows at least like $2.62^K$, instead of $2.45^K$. All examples are proved with exact or interval arithmetic. These are results about idealised lenses; such alignments are not expected to be seen in practice.

## 1. The question

A single plane with $g\ge 2$ point masses makes at most $5g-5$ images of a point source (Khavinson and Neumann 2006), and this number is reached (Rhie 2003). For masses at different distances the maximum is mostly unknown. Write $N(g_1,\dots,g_K)$ for the largest number of nondegenerate images when plane $k$, counted from the observer, holds $g_k$ masses.

What was public on 24 December 2026, as far as I could find:

- $N(1,1)=6$ (Erdl and Schneider 1993; Petters 1997; Mao, Witt and An 2014).
- Upper bounds. An anonymous preprint (Anonymous 2026, 1 October), improving Perry (2021), bounds $N$ by the number of nonzero complex solutions that a polynomial system of this shape can have (the Bernstein, or BKK, count): 14 for (1,2) and (2,1), 18 for (1,1,1), 26 for (1,3), 33 for (2,2), and $2\times3^{K-1}$ for one mass in each of $K$ planes. An (2026, 18 October) gives the same numbers, by direct computation in the smaller cases and with a partly heuristic argument in general. Jung (2026a, December) also gives a proof for all $K$.
- Besevic (2026, 30 November) gives formally verified lenses with 12 images for (1,2) and (2,1), 24 for (3,1) and 29 for (2,2).
- Vats (2026, 5 December) gives certified lenses with 12 images for (1,2) and (2,1) and 14 for (1,1,1), and asks whether the bound 18 for (1,1,1) is reached, noting that 16 or 18 images would raise the growth rate per plane to $16^{1/3}$ or $18^{1/3}$. For one mass and $g$ masses, Vats shows $N(1,g)\ge6g$ under a condition shown there for $g\le3$: that a sheared one-plane lens reaches the $5g-1$ images allowed by An and Evans (2006).
- Composition: placing one lens system in front of another, suitably scaled, gives at least the product of the two image numbers (Besevic 2026, with a formal proof; Vats 2026). One mass alone makes 2 images, so for (1,g) this gives $2(5g-5)=10g-10$.
- For (2,2), the product 25 of Keeton, Lundberg and Perry (2023) was raised to 29 (Besevic 2026; Vats 2026) and 31 (Jung 2026b).

The results of this paper are:

| Masses per plane | Known before | Here | Upper bound |
|---|---|---|---|
| (1,2), (2,1) | 12 | **14, exact** | 14 |
| (1,1,1) | 14 | **18, exact** | 18 |
| (1,3), (3,1) | 24 for (3,1), hence for (1,3) by reversal | at least 24, as a case of the next row | 26 |
| (1,g), (g,1), every $g\ge2$ | $10g-10$; 12 for $g=2$, 24 for $g=3$ | **at least $10g-6$** | $2(g^2+g+1)$ |
| (1,1,1,1) | 36 | at least 38 | 54 |

## 2. Lens equation

Positions are complex numbers (angles on the sky) and a bar is complex conjugation. With $x_1=x$ the image position,

$$a_j=\overline{\sum_l \frac{m_{j,l}}{x_j-p_{j,l}}},\qquad x_k=x-\sum_{j<k}\beta_{jk}\,a_j,\qquad y=x-\sum_j a_j. \tag{1}$$

Here $y$ is the source, $p_{j,l}$ are the mass positions, and $m_{j,l}>0$ is the squared Einstein angle that the mass would have alone. For planes at comoving distances $t_1<\dots<t_K$, in units of the source distance in a flat universe, $\beta_{jk}=(t_k-t_j)/(t_k(1-t_j))$, which lies between 0 and 1. For two planes every $\beta$ in $(0,1)$ occurs: given $t_2$, take $t_1=t_2(1-\beta)/(1-\beta t_2)$. An image is a solution $x$ for which no $x_k$ sits on a mass. It is nondegenerate if the Jacobian determinant $\det J$ of $x\mapsto y$ is not zero there. The magnification of an image is $1/\det J$, and its sign is the parity.

## 3. An upper bound with an elementary proof

**Theorem 1.** *One mass in front of $g$ masses, or $g$ masses in front of one mass, makes at most $2(g^2+g+1)$ nondegenerate images, for every choice of masses, positions, distances and source.*

For $g=1,2,3$ this is 6, 14, 26. The numbers are not new: 6 is due to Petters (1997) and the general value to Anonymous (2026) and An (2026). The number $2(g+1)^2$ from which the proof starts is the bound of Perry (2021) for this case, and An (footnote 5) finds the reduction by $2g$ as a mixed volume of the same kind of two-variable polynomials. What is added here is a direct proof that uses only Bézout's theorem and the behaviour at two points at infinity.

*Proof.* Reversing the light path exchanges observer and source and reverses the order of the planes, with the same number of images (Supplement S4). So take the single mass in front, at the origin with weight 1. Write $\beta$ for $\beta_{12}$, and $m_l$, $p_l$ for the back masses. Set $z=x$ and $w=\bar x$, and treat them as independent. Since $x_2=z-\beta/w=(zw-\beta)/w$, equation (1) and its conjugate become, after clearing denominators,

$$P=(zw-1-yw)\,A-zw\,B=0,\qquad A=\prod_l(zw-\beta-\bar p_l z),\qquad B=\sum_l m_l\prod_{k\ne l}(zw-\beta-\bar p_k z),$$

$$Q=(zw-1-\bar y z)\,A'-zw\,B'=0,\qquad A'=\prod_l(zw-\beta-p_l w),\qquad B'=\sum_l m_l\prod_{k\ne l}(zw-\beta-p_k w).$$

Every image gives a common zero $(z,w)$ with $z$ and $w$ finite and nonzero, and different images give different zeros. Both $P$ and $Q$ have degree $g+1$ in $z$ and $g+1$ in $w$. On the product of two Riemann spheres, two such curves without a common component meet in exactly $2(g+1)^2$ points, counted with multiplicity (Bézout's theorem for this surface; see Shafarevich 2013, Chapter 4).

*Points at infinity.* Near $z=\infty$, $w=0$ put $s=1/z$. Then

$$s^{g+1}P=(w-s-yws)\prod_l(w-\beta s-\bar p_l)-sw\,\sum_l m_l\prod_{k\ne l}(w-\beta s-\bar p_k),$$

$$s^{g+1}Q=(w-s-\bar y)\prod_l(w-\beta s-p_l ws)-sw\,\sum_l m_l\prod_{k\ne l}(w-\beta s-p_k ws).$$

At $s=w=0$ the first vanishes to order at least 1. In the second, the first term has order at least $g$ and the other order at least $g+1$. So the intersection multiplicity there is at least the product of the two orders, $g$. Exchanging $z$ and $w$ exchanges $P$ and $Q$ up to conjugating the parameters, so the same holds at $z=0$, $w=\infty$. These two points are not images, which leaves at most $2(g+1)^2-2g=2(g^2+g+1)$.

*No common component.* Suppose first that $y\ne0$, $p_l\ne0$ and $p_l\ne y$ for all $l$. On the line $z=\infty$ (that is, $s=0$), $P$ restricts to $w\prod_l(w-\bar p_l)$ and $Q$ to $(w-\bar y)\,w^g$. Neither vanishes identically or at $w=\infty$, so $w=0$ is their only common zero on this line. There the lowest-order part of $P$ is a nonzero multiple of $w-s$, and that of $Q$ is a nonzero multiple of $(w-\beta s)^g$. The lowest-order part of a common component through this point would divide both, which is impossible because $\beta\ne1$. So a common component does not meet the line $z=\infty$, and by symmetry it does not meet $w=\infty$. A curve that misses both lines has degree zero in both variables, so there is none.

*Remaining parameters.* If some of these inequalities fail, take any finite set of nondegenerate images. By the implicit function theorem they persist, distinct and nondegenerate, under every sufficiently small change of parameters, and some such change makes the inequalities true. So the bound holds there too. $\square$

The algebra was also checked by computer for $g=1,2,3$ (Supplement S8).

*What is not covered.* Under the three inequalities the count includes degenerate images. If one of them fails, degenerate images are not bounded by this argument. Exact alignments can even give a ring of images.

## 4. One mass and two masses: fourteen images

**Theorem 2.** $N(1,2)=N(2,1)=14$.

The lens has front mass 1 at 0; back masses 0.72 at 1.12 and 0.28 at $0.04+0.72i$; $\beta=0.82$; and the source at $0.66+0.40i$. It has exactly 14 images, 7 of each parity (Figure 1). The smallest $|\det J|$ is 0.132 and the two closest images are 0.062 apart. All 14 solutions of $P=Q=0$ with $z$ and $w$ finite are images, that is, they satisfy $w=\bar z$. This meets the bound of Theorem 1. A (2,1) lens with 14 images is in Supplement S2.

![](fig/fig_lens12_14.png)

**Figure 1. The 14-image lens.** Left: images, masses and critical curves. Right: the number of images as a function of the source position. The star is the source used.

*How the count is proved.* The exact resultant of the two polynomials is computed over the rationals and all its roots are isolated. For each root, interval arithmetic proves either that it is not an image or, by a Krawczyk test (Krawczyk 1969), that a small box around it contains exactly one nondegenerate image. No root was left undecided. A second proof subdivides a square that must contain all images and uses no elimination; it shares the interval evaluation of (1) with the first. Two separately written programs search from many starting points and refine to 40 or 50 digits. All four give 14 (Supplement S3).

## 5. Three masses at three distances: eighteen images

**Theorem 3.** $N(1,1,1)=18$.

An (2026) suspected that for one mass in each plane the bound $2\times3^{K-1}$ may be reached for every $K$. This confirms it for $K=3$; $K=2$ was known.

*An example with 18.* Take masses $1$, $\frac{683}{500}$, $\frac{733}{2000}$ at $0$, $\frac{121}{200}$, $\frac{149}{250}$, distances $t=\frac{793}{2000}$, $\frac{63}{125}$, $\frac{241}{400}$, and source $\frac{1817}{1000}$. All three masses and the source lie on one line. This lens has exactly 18 images, 9 of each parity (Figure 2). The smallest $|\det J|$ is 0.167 and the two closest images are 0.054 apart. Both rigorous programs of Section 4 give exactly 18, and a third interval proof, written separately, confirms at least 18 (Supplement S3).

![](fig/fig_lens111_18.png)

**Figure 2. The 18-image lens with one mass in each of three planes.** Panels as in Figure 1.

*No lens has more.* This bound is due to Anonymous (2026) and An (2026); the argument for this case, following An, is short. Put $u_k=x_k-p_k$ and $v_k=\bar u_k$, so that $a_j=m_j/v_j$. Images are solutions of

$$u_k=u_1+p_1-p_k-\sum_{j<k}\beta_{jk}\frac{m_j}{v_j}\quad(k=2,3),\qquad y=u_1+p_1-\sum_{j=1}^3\frac{m_j}{v_j}, \tag{2}$$

and of the three conjugate equations. Treat the six numbers $u_k$, $v_k$ as independent and complex. None of them is zero at an image, because $u_k=0$ is a ray that hits a mass. A nondegenerate image is an isolated, simple solution. Bernstein's theorem (1975) bounds the number of isolated solutions with all coordinates nonzero, for every choice of the coefficients, by the mixed volume of the six Newton polytopes. This mixed volume was computed exactly, for two forms of the system, and again with a separate program: it is 18 (Supplement S8). $\square$

*Where the lens comes from.* Some three-plane lenses with all masses on one line have two complete Einstein rings at the same time. They are easy to write down (Supplement S6). A small change of the parameters breaks each ring into separate images. The search that found 18 started from such lenses. In the best cases there seem to be six images from each ring and six others, but this count is an explanation, not part of the proof.

## 6. One mass in front of many

**Theorem 4.** $N(1,g)=N(g,1)\ge10g-6$ *for every* $g\ge2$.

For $g=2$ this is 14 again, the maximum. For $g=3$ it is 24, the number that Besevic (2026) reached with an explicit (3,1) lens: a nearly equilateral triangle with a light mass behind it. Reversing the light path turns that lens into the kind used here. So $24\le N(1,3)=N(3,1)\le26$. The value 25 is excluded. For a source off the caustics the numbers of images of the two parities differ by $\prod_k(1-g_k)=0$ (Petters 1995), so the count is even; and nondegenerate images persist when the source is moved slightly off a caustic.

The idea is to put a very light mass exactly in front of one image of a lens that already makes $5g-5$ images, chosen so that the tidal field of the back masses vanishes at that image. The light mass then does three things. It leaves the other $5g-6$ images almost unchanged. Rays that pass very close to it are bent so much that they see the whole back lens once more, which adds another $5g-6$. And around it there is an almost perfect Einstein ring, which the next term of the back lens's field, of threefold symmetry, breaks into 6 images. The sum is $2(5g-6)+6=10g-6$.

The last step is known for a single plane. Rhie (2003) placed a small mass at an image where the tidal field vanishes. Sète, Luce and Liesen (2015) showed in general that a small mass at an image with $R'=0\ne R''$ creates at least six images near it, so that a one-plane lens with the maximal number of images stays maximal. Besevic's (3,1) lens, with the light path reversed, is an example of the two-plane arrangement for $g=3$, although it is not described in this way there. What is new here is the use of a different plane, which repeats the other $5g-6$ images, and the proof for every $g$.

For the proof, let $R(u)=\sum_l m_l/(u-p_l)$ belong to one plane, with source 0. Its images are the solutions of $\overline{R(u)}=u$, and $\det J=1-|R'(u)|^2$.

**Lemma 1.** *For every $g\ge2$ there is a one-plane lens with $g$ masses and source 0 that has at least $5g-5$ nondegenerate images, one of which, $u_0$, satisfies $R'(u_0)=0$ and $R''(u_0)\ne0$.*

For $g=2$ take masses $\frac12$ at $\pm\frac1{\sqrt2}$ and $u_0=i/\sqrt2$. For $g=3$ take a small equilateral triangle and $u_0=0$, its centre. For $g\ge4$ take Rhie's lens, a regular polygon with a small mass at the centre, with its size tuned so that $R'$ vanishes exactly at an image. The details are in Supplement S5.

**Lemma 2.** *Let a one-plane lens with $g$ masses and source 0 have $M$ nondegenerate images, one of which, $u_0$, has $R'(u_0)=0\ne R''(u_0)$. Then $N(1,g)\ge2M+4$.*

*Proof.* Use this lens as the back plane and put a front mass $\mu>0$ at $u_0$, with source $y=0$. The images are the zeros of

$$f(x)=x-a-\overline{R(x_2)},\qquad a=\frac{\mu}{\overline{x-u_0}},\qquad x_2=x-\beta a. \tag{3}$$

The proof uses the implicit function theorem several times: a nondegenerate zero of a limiting equation persists, and stays nondegenerate, when the parameter is close to its limit.

*Choice of $\beta$.* Let $G_\beta(U)=U-(1-\beta)u_0-\beta\overline{R(U)}$. For $\beta=1$ its zeros include the $M$ images. So we can fix $\beta<1$, close to 1, such that $G_\beta$ has $M$ distinct nondegenerate zeros, one near each image. Since $G_\beta(u_0)=0$, the zero near $u_0$ is $u_0$ itself. Call the others $U_1,\dots,U_{M-1}$. Now $\beta$ stays fixed and $\mu\to0$. Write $s=\sqrt\mu$.

*(i) Images away from $u_0$.* There $f(x)\to x-\overline{R(x)}$ together with its first derivatives. The $M-1$ images other than $u_0$ persist.

*(ii) Images at a distance of order $\mu$.* Put $x=u_0+\mu z$ with $z\ne0$. At $\mu=0$ we have $x_2=U=u_0-\beta/\bar z$ and $f=G_\beta(U)/\beta$. The map from $z\ne0$ to $U\ne u_0$ is a diffeomorphism, so $U_1,\dots,U_{M-1}$ give $M-1$ nondegenerate zeros, which persist.

*(iii) Images at a distance of order $\sqrt\mu$.* Put $x=u_0+s(1+s\rho)e^{i\theta}$ and $c=R''(u_0)/2$. Because $R(u_0)=\bar u_0$ and $R'(u_0)=0$, the function $f/\mu$ is smooth in $(\rho,\theta,s)$ down to $s=0$, and there $f=0$ becomes

$$2\rho=\bar c\,(1-\beta)^2e^{-3i\theta}. \tag{4}$$

The right side is real for exactly six angles, and each gives one $\rho$. At these solutions the derivative of (left minus right) with respect to $\rho$ is 2, and with respect to $\theta$ it is $i$ times a nonzero real number. So all six are nondegenerate and persist.

For small $\mu$ the three groups lie at different scales of distance from $u_0$, so they are disjoint, and within each group the limits are distinct. None of these rays hits a mass. The total is $2(M-1)+6=2M+4$. $\square$

With $M=5g-5$ this gives $10g-6$, and Theorem 4 follows. $\square$

*Check.* Building the lens from this recipe for $g=2,\dots,12$, and proving each image in its own disc with interval arithmetic, gave $10g-6$ images every time.

*Examples with simpler numbers.* For (1,3), in the same spirit as Besevic's lens, take a front mass $\frac1{50}$ at 0; back masses $\frac13$ at $\frac{11}{20}$ and $-\frac{11}{40}\pm\frac{19}{40}i$; $\beta=\frac45$; and source 0. This lens has exactly 24 images, 12 of each parity (Figure 3), with smallest $|\det J|$ 0.139. For (1,4) an explicit lens has exactly 34, by one of the two rigorous programs; the other did not finish (Supplement S2, S3).

![](fig/fig_lens13_24.png)

**Figure 3. The 24-image lens: a light mass in front of the centre of a triangle.** Left: all images. Middle: the region around the front mass. Right: the number of images as a function of the source position.

I do not know whether 26 images are possible for (1,3). About 40 minutes of random search did not exceed 24, which proves nothing. For large $g$ the gap between $10g-6$ and $2(g^2+g+1)$ is wide.

## 7. More planes

**Theorem 5 (composition).** $N(g_1,\dots,g_K,h_1,\dots,h_L)\ge N(g_1,\dots,g_K)\,N(h_1,\dots,h_L)$.

This is due to Besevic (2026), with a formally verified proof, and to Vats (2026); both generalise the method of Keeton, Lundberg and Perry (2023) for single planes. A short direct proof is given in Supplement S7. With the theorems above it gives the following.

- **One mass in each of $K$ planes.** At least $18^m$ images for $K=3m$, and $6\times18^m$ for $K=3m+2$. For four planes a separate example has 38 images (Supplement S2), which gives $38\times18^{m-1}$ for $K=3m+1\ge4$. For $K=3,\dots,8$ this is 18, 38, 108, 324, 684, 1944, where the earlier examples gave 14, 36, 84, 216, 504, 1296. The growth factor per plane is at least $18^{1/3}=2.6207$, up from $\sqrt6=2.4495$. The upper bound $2\times3^{K-1}$ allows at most 3.
- **Planes with $1,g,1,g,\dots$ masses, $2m$ planes.** At least $(10g-6)^m$.
- **Other small cases.** $N(1,2,2)\ge70$ by composition. Separate examples with a very light front mass, similar to Lemma 2, give $N(1,2,1)\ge30$ and $N(1,3,1)\ge50$, where composition gives 28 and 48.

## 8. Would such a lens occur in nature?

Almost certainly not where we could see it. Suppose the front mass is a star of 0.3 solar masses at 2.4 kpc, with the source at 8 kpc. The 14-image lens needs a binary of 1.2 and 0.47 solar masses at 5.6 kpc, with a projected separation of 6.2 au. These are ordinary stars. The 14-image region has area 0.0031 squared Einstein angles. A circle of radius 0.019 Einstein angles, or 16 microarcseconds, fits inside it around the chosen source, which is larger than the disc of a typical star in the Galactic bulge.

The alignment is the obstacle. With a lensing probability of about $2\times10^{-6}$ per plane, an optimistic estimate for $10^9$ monitored stars is $4\times10^{-6}$ such events at any time, even if every lens in the second plane were a suitable binary in a suitable position. The images would spread over about 2.7 milliarcseconds, and surveys measure only their summed light, 40 times the unlensed brightness. The 14 images have magnifications from 0.0075 to 7.6 in absolute value. The 18-image and 24-image lenses are more delicate still: their faintest images have magnification 0.00003 and 0.0001, and moving the source by about 0.0015 and 0.003 in the units of the figures can already lose images. The results are therefore mathematical statements about ideal point masses.

## 9. Limits

The lens equation assumes thin planes, weak deflection, point masses and a flat universe. The two-plane results use only $0<\beta<1$, so they do not depend on flatness. The upper bounds count nondegenerate images only; exact alignments can give whole rings. The counts for (1,1,1,1), (1,2,1) and (1,3,1) are lower bounds for the lenses given: every listed image is proved, but not that there are no others. The lenses of Theorem 4 become extremely delicate as $g$ grows. Statements about what was known rest on searches made on 24 December 2026; the subject moved quickly that month, and an unindexed result may exist.

## Use of AI tools

The analysis, the programs, the proofs and the text were produced with AI tools (Anthropic's Claude). AI is not an author. The author takes responsibility for the content. All checks described here were carried out by AI tools; the work has not been peer reviewed.

## Data and code

The data package holds the exact parameters of every lens, a list of all images found, a program that checks each image, and the programs and logs behind the counts. It is available from the author at cole@co-dex.io.

## References

- An, J. (2026). Upper bounds on the number of images produced by point-mass lenses at different distances. arXiv:2610.25594 (preprint, 18 October 2026).
- Anonymous (2026). Sparse algebraic image bounds for multiplane point-mass lenses. Zenodo, doi:10.5281/zenodo.23075650 (1 October 2026).
- An, J. H., and Evans, N. W. (2006). Mon. Not. R. Astron. Soc. 369, 317.
- Bernstein, D. N. (1975). Funct. Anal. Appl. 9, 183.
- Besevic, I. (2026). A negative answer to Perry's multiplane gravitational lensing product question: explicit counterexamples and formal proof in Lean 4. Zenodo, doi:10.5281/zenodo.24695982 (30 November 2026).
- Erdl, H., and Schneider, P. (1993). Astron. Astrophys. 268, 453.
- Jung, H. C. (2026a). A transfer matrix for the full-support mixed volume of a multiplane point-mass lens system. Zenodo, doi:10.5281/zenodo.25079358 (December 2026).
- Jung, H. C. (2026b). Thirty-one certified real images and the collinear ordering atlas for the two-plane (2,2) gravitational lens. Zenodo, doi:10.5281/zenodo.25340120 (17 December 2026).
- Keeton, C. R., Lundberg, E., and Perry, S. (2023). Multiplane gravitational lenses with an abundance of images. J. Math. Phys. 64, 032502; arXiv:2302.11735.
- Khavinson, D., and Neumann, G. (2006). Proc. Am. Math. Soc. 134, 1077.
- Krawczyk, R. (1969). Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken. Computing 4, 187.
- Mao, S., Petters, A. O., and Witt, H. J. (1999). Properties of point mass lenses on a regular polygon and the problem of maximum number of images. In: The Eighth Marcel Grossmann Meeting, pp. 1494-1496. World Scientific. Cited in the supplement.
- Mao, S., Witt, H. J., and An, J. H. (2014). Mon. Not. R. Astron. Soc. 437, 1554; arXiv:1310.5486.
- Perry, S. (2021). Anal. Math. Phys. 11, 52; arXiv:1911.01454.
- Petters, A. O. (1995). J. Math. Phys. 36, 4263.
- Petters, A. O. (1997). J. Math. Phys. 38, 1605.
- Rhie, S. H. (2003). n-point gravitational lenses with 5(n-1) images. arXiv:astro-ph/0305166.
- Sète, O., Luce, R., and Liesen, J. (2015). Creating images by adding masses to gravitational point lenses. arXiv:1405.2785.
- Shafarevich, I. R. (2013). Basic Algebraic Geometry 1, 3rd ed. Springer.
- Vats, J. (2026). A two-plane point-mass lens with 29 images and block-composition lower bounds for multiplane gravitational lensing. Zenodo, doi:10.5281/zenodo.24862418 (version of 5 December 2026).
- Werner, M. C. (2007). A Lefschetz fixed point theorem in gravitational lensing. J. Math. Phys. 48, 052501; arXiv:math-ph/0703050. Cited in the supplement.
