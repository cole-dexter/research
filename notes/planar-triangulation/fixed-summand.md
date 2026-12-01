# The fixed-summand triangulation profile

**Cole Dexter and GPT 6.2 Astra** · December 1, 2026 UTC

How much can adding a fixed set increase the square root of the triangulation count? For every sufficiently large cardinality, the optimal leading term depends only on the additive rank of the summand and the volume of its lifted convex hull. This gives the strict planar triangulation inequality eventually for each fixed summand of rank at least three, and for each fixed rank-two summand missing lattice points in its hull.

Let $B$ be a fixed finite noncollinear subset of the plane. Translate $B$ to contain zero. Its difference group $\Gamma=\langle B-B\rangle_{\mathbb Z}$ is free abelian of rank $d\ge2$. Choose an isomorphism $\phi:\mathbb Z^d\to\Gamma$, and set $U=\phi^{-1}(B)$, $P=\operatorname{conv} U$ and $V=\operatorname{vol}_d(P)>0$, with lattice covolume one. Integral changes of basis and lattice translations preserve $V$. The real-linear extension $T:\mathbb R^d\to\mathbb R^2$ of $\phi$ is onto. Its restriction to $\mathbb Z^d$ is injective, including when $d>2$.

Write $\tau(A)=2|A|-b_A-2=|A|+i_A-2$ for the number of triangles in a triangulation of a finite noncollinear set $A$, where $b_A,i_A$ count its occupied boundary and interior sites. Put
$$
 D_B(A)=\sqrt{\tau(A+B)}-\sqrt{\tau(A)},\qquad
 F_B(n)=\min_{|A|=n} D_B(A),
$$
where the minimum ranges over all noncollinear $n$-point subsets of the plane, $n\ge3$. The Matolcsi–Ruzsa conjecture asks whether $D_B(A)\ge\sqrt{\tau(B)}$ for every such pair. The minimum exists since only finitely many pairs of integer triangulation counts are possible at fixed $n,B$. Let
$$
 \beta=1-\frac1d,\qquad \alpha=\frac12-\frac1d,\qquad
 \rho=\frac1{2d},\qquad c=dV^{1/d}.
$$

**Theorem.** As $n\to\infty$,
$$
 \frac{c}{\sqrt2}-O_B(n^{-\rho})\le
 \frac{F_B(n)}{n^\alpha}\le
 \frac{c}{\sqrt2}+O_B(n^{-1/d}). \tag{1}
$$
For any sequence of admissible $A$ with $n=|A|\to\infty$,
$$
 \frac{D_B(A)}{n^\alpha}\longrightarrow\frac{c}{\sqrt2}
 \quad\Longleftrightarrow\quad
 \frac{|A+B|-n}{n^\beta}\longrightarrow c. \tag{2}
$$
Every sequence in (2) differs in $o(n)$ sites from a translate of $\phi(P_n)$, where $P_n$ is the smallest member of the nested family $tP\cap\mathbb Z^d$ containing at least $n$ sites. In particular, a single coset of $\Gamma$ contains $n-o(n)$ points of $A$. Quantitatively, if $0\le\delta\le\delta_B$, $n$ is sufficiently large and $D_B(A)\le(c/\sqrt2)(1+\delta)n^\alpha$, the symmetric difference with a suitable translate is $O_B(n\sqrt{\delta+n^{-\rho}})$.

## Three planar estimates

Write $I=A\cap\operatorname{int}\operatorname{conv} A$, $i=|I|$, $g(X)=|X+B|-|X|$, $C=A+B$, $g=g(A)$, and $\Delta=\tau(C)-\tau(A)$. Then
$$
 0\le g\le g+g(I)\le\Delta\le 2g-b_B\le2g. \tag{3}
$$
Indeed, $0\in B$ and $I+B\subset\operatorname{int}\operatorname{conv} C$, giving the first inequalities by the formula $\tau(A)=|A|+i-2$. The upper bound uses $b_C\ge b_A+b_B$, proved in Böröczky–Hoffman, Lemma 3, and recorded in the source article after its equation (3). For completeness, take the union of the edge normals of the two hulls. For a normal $u$, let $A_u,B_u,C_u$ be the occupied supporting faces. Then $C_u=A_u+B_u$ and the one-dimensional sumset bound gives $|C_u|-1\ge(|A_u|-1)+(|B_u|-1)$. Summing gives the occupied boundary counts. A normal that exposes only a vertex contributes zero to its polygon's sum. [Böröczky–Hoffman, Lemma 3](https://arxiv.org/abs/1311.0531) · [Böröczky–Matolcsi–Ruzsa–Santos–Serra](https://arxiv.org/pdf/1812.04117#page=3)

Choose two real-linearly independent vectors $u,v\in B$. For $r,s$ the numbers of occupied lines parallel to $u,v$, respectively,
$$
 b_A\le 2r+2s-4\le4g-4. \tag{4}
$$
On each occupied line parallel to $u$, moving the last occupied point by $u$ gives a new point, so $r\le g$. Likewise $s\le g$. The two outermost of the $r$ lines have at most $2s$ occupied points together. Each intervening line meets the polygon boundary in at most two points. Noncollinearity gives $r,s\ge2$.

## The cardinality input

Let $\xi(m)=\min_{Y\subset\mathbb Z^d,\ |Y|=m}|Y+U|$. Ruzsa's Theorems 3.2 and 3.3, equations (3.7) and (3.9), give
$$
 cm^\beta-O_B(m^{\beta-\rho})\le\xi(m)-m
       \le cm^\beta+O_B(m^{\beta-1/d})
 \qquad(m\ \text{large}). \tag{5}
$$
The cited result is a cardinality estimate. Ruzsa also states an abstract-group version of his qualitative cardinality asymptotic in Theorem 3.4. [Ruzsa, *Sets of sums and commutative graphs*, Studia Sci. Math. Hungar. 30 (1995), 127–148, pp. 131–132](https://real-j.mtak.hu/5473/1/StudScientMath_30.pdf#page=134)

For any finite $X\subset\mathbb R^2$, decompose $X$ by cosets of $\Gamma$. Identify each piece with a set in $\mathbb Z^d$ and translate these finitely many sets far enough apart in $\mathbb Z^d$ to keep their enlargements by $U$ pairwise disjoint. This preserves both $|X|$ and $|X+B|$. Thus the lower bound in (5) applies to $g(X)$ on the full plane. The packed pieces may have any specified separation.

## Proof of the profile and the equivalence

For the lower bound assume $D=D_B(A)\le M n^\alpha$, with $M=c/\sqrt2+1$, since the complementary range already satisfies it. Then
$$
 g\le\Delta=D(2\sqrt{\tau(A)}+D)=O_B(n^\beta).
$$
By (4), $i=n-O_B(n^\beta)$, in particular $i\ge n/2$ eventually. The mean value theorem gives $i^\beta=n^\beta+O_B(n^{\beta-1/d})$. Apply (5) separately to $I$ and $A$, and use (3), to obtain
$$
 \Delta\ge g+c n^\beta-O_B(n^{\beta-\rho}),\qquad
 \Delta\ge2c n^\beta-O_B(n^{\beta-\rho}). \tag{6}
$$
Also $2\sqrt{\tau(A)}+D\le2\sqrt{2n}\,(1+O_B(n^{-1/d}))$. Dividing the second bound in (6) by this expression proves the lower bound in (1).

For each $n$, map an $n$-point lattice minimizer of $\xi(n)$ into the plane by $\phi$. Its growth remains $g=\xi(n)-n=O_B(n^\beta)$. A collinear image would have $g\ge n$ since $B$ contains a shift transverse to its line, so for large $n$ the image is admissible. As $\tau(A)=2n-O_B(n^\beta)$ by (4) and $\Delta\le2g$,
$$
 D=\frac{\Delta}{\sqrt{\tau(C)}+\sqrt{\tau(A)}}
 \le \frac{g}{\sqrt{\tau(A)}}\le
 \frac c{\sqrt2}\,n^\alpha(1+O_B(n^{-1/d})).
$$
This proves the upper bound at every sufficiently large cardinality.

If $g/n^\beta\to c$, the same argument and the uniform lower bound give $D/n^\alpha\to c/\sqrt2$. Conversely, a sequence with $D/n^\alpha\to c/\sqrt2$ has $g=O_B(n^\beta)$ and $\Delta=2D\sqrt{\tau(A)}+D^2\le (2c+o(1))n^\beta$. The first bound in (6) gives $g\le(c+o(1))n^\beta$, and (5) gives the matching lower bound. More quantitatively, $D\le(c/\sqrt2)(1+\delta)n^\alpha$, $0\le\delta\le1$, gives
$$
 g\le c n^\beta(1+2\delta+O_B(n^{-\rho})). \tag{7}
$$
Here one may take $M=\sqrt2c+1$ in the derivation of (6).

## Stability

Apply Barber–Erde–Keevash–Roberts, Theorem 1.1, to a packed lattice representative $Y$ of $A$. Their result gives $|Y\triangle(z+P_n)|<K n\sqrt\varepsilon$ when $g\le c n^\beta(1+\varepsilon)$ and $Kn^{-\rho}<\varepsilon<K^{-1}$, with $K$ depending on $U$. In (7), choose $\varepsilon=C_B(\delta+n^{-\rho})$, with $C_B$ sufficiently large, $n$ large, and $\delta_B>0$ sufficiently small. At the packing stage, place distinct pieces at pairwise distance greater than $\operatorname{diam} P_n$, in addition to separating their enlargements. Hence a translate of $P_n$ can intersect at most one piece. It intersects one because the symmetric-difference bound is smaller than $n$ after decreasing $\delta_B$ and increasing the size threshold. Move that translate back into the original coset of this piece. Its intersection with $A$ has exactly the same cardinality as its intersection with $Y$ before undoing the packing. This proves the quantitative claim. An $o(n)$ symmetric-difference estimate alone allows exceptional sites with large vertex boundary. [Barber, Erde, Keevash and Roberts, *Isoperimetric stability in lattices*, Proc. Amer. Math. Soc. 151 (2023), Theorem 1.1](https://doi.org/10.1090/proc/16439)

## A concrete extremizing family

For integers $k\ge d$, set $A_k=\phi(kP\cap\mathbb Z^d)$. Carathéodory's theorem writes every point of $(k+1)P$ as a sum of at most $d+1$ vertices of $P$ with nonnegative coefficients totaling $k+1$. One coefficient is at least one. For a lattice point, subtracting that vertex leaves a lattice point of $kP$. Every vertex belongs to $U$, so $A_k+B=A_{k+1}$.

Ehrhart's theorem gives $N(k)=|A_k|$ as a polynomial of degree $d$ with leading coefficient $V$. For each edge of the planar polygon $T(P)$, choose an exposing functional. Its composition with $T$ exposes a proper lattice face of $P$ whose points map to that edge. Since the lattice points of $kP$ include its vertices, the planar convex hull of $A_k$ is $kT(P)$. Thus $b_{A_k}$ counts lattice points on the union of the dilates of these finitely many exposed faces. Intersections of faces are faces or empty, so inclusion–exclusion and Ehrhart's theorem give a polynomial in integer $k\ge1$ of degree at most $d-1$. Consequently $\tau(A_k)$ is a polynomial of degree $d$ with leading coefficient $2V$. Subtracting successive polynomial values before taking the quotient of square roots yields $D_B(A_k)\sim d\sqrt{V/2}\,k^{d/2-1}$. Dividing by $N(k)^\alpha$ gives $c/\sqrt2$. [Beck and Robins, *Computing the Continuous Discretely*, Theorem 3.8](https://math.sfsu.edu/beck/ccd.html)

## Consequences for the source conjecture

In rank two, $\Gamma$ is a planar lattice, and $V$ is polygon area divided by its covolume. Pick's theorem gives $\tau(A_k)=2Vk^2$, so $D_B(A_k)=\sqrt{2V}$ exactly for every $k\ge2$. With $h_\partial,h_\circ$ the counts of missing boundary and interior lattice sites of $B$ in its polygon, Pick gives
$$
 2V-\tau(B)=h_\partial+2h_\circ.
$$
Hence if $B$ is unsaturated in its affine difference lattice, all sufficiently large admissible $A$ satisfy $D_B(A)>\sqrt{\tau(B)}$. For saturated $B$, the limiting conjectured constant is attained along the displayed family. The estimates leave open the sign of $D_B(A)-\sqrt{\tau(B)}$ at other finite configurations. For $d\ge3$, $\alpha>0$ gives uniform divergence of $D_B(A)$, and again all sufficiently large $A$ satisfy the strict source inequality. All thresholds permit dependence on the fixed $B$.

### Two saturated polygons on a fixed dilation ray

Let $P,Q$ be full-dimensional polygons in a common lattice $\Lambda$ of covolume one in area coordinates. Take $B=P\cap\Lambda$ and $A_k=kQ\cap\Lambda$. Then the conjecture holds for all sufficiently large integers $k$. If $P,Q$ are positive homothetic copies of each other, it holds with equality for all $k\ge1$.

To prove this, write $Q=\{x : u_j\cdot x\le h_j\text{ for every }j\}$ with one inequality per edge. Set $p_j=\max_{b\in B}u_j\cdot b$, and let $w_j$ be the width of $P$ in that functional. A lattice point $x$ of $kQ+P$ satisfies $u_j\cdot x\le kh_j+p_j$. If at most one index has slack less than $w_j$, choose $b\in B$ attaining $p_j$ at that index (or any $b$ when there is none). At every other index, the full width of slack ensures $u_j\cdot(x-b)\le kh_j$. The same inequality holds at the chosen index by construction, hence $x-b\in kQ\cap\Lambda$.

Consequently every missing lattice site belongs to two fixed-width strips about the shifted supporting lines. Oppositely directed parallel strips become disjoint for large $k$ because $Q$ has positive width. For a nonparallel pair the intersection has bounded diameter independently of $k$. A fixed lattice has uniformly bounded point count inside all translates of a fixed-radius disk. There are finitely many pairs, so the number of missing sites is $O_{P,Q}(1)$. The sumset has hull $kQ+P$. Pick's theorem therefore gives $\tau(A_k+B)=2\operatorname{area}(kQ+P)+O_{P,Q}(1)$.

The area polynomial of $kQ+P$ has linear coefficient twice the mixed area of $Q$ and $P$. For nonhomothetic polygons the mixed-area inequality makes the coefficient strictly larger than $2\sqrt{\operatorname{area}(Q)\operatorname{area}(P)}$. After multiplying areas by two, this linear surplus dominates the bounded loss from missing sites in the squared triangulation inequality. For positively homothetic lattice polygons, translating corresponding vertices to zero makes the scale ratio rational. In lowest terms it gives $P=aR$, $Q=bR$ for a lattice polygon $R$ and coprime positive integers $a,b$. Each vertex of $P$ is divisible by $a$ and the matching vertex of $Q$ by $b$. Lattice polygons have the integer decomposition property by unimodular triangulation. It gives $A_k+B=(kb+a)R\cap\Lambda$, after translation, and Pick gives equality. This equality for saturated homothetic sets was already recorded in the conjecture's source. [Böröczky et al., introduction](https://arxiv.org/pdf/1812.04117#page=3)

## Examples

**Rank-two example.** For $B=\{(0,0),(1,0),(0,1),(2,1)\}$, the difference lattice is $\mathbb Z^2$. Its hull has area $3/2$ and its missing boundary site is $(1,1)$. Thus $\tau(B)=2$, and the profile tends to $\sqrt3$. The square-root increment of the displayed $A_k$ equals $\sqrt3$ for $k\ge2$.

**Rank-three example.** Take $B=\{(0,0),(1,0),(0,1),(\sqrt2/4,1/4)\}$. The three differences freely generate $\Gamma$, and its lift is the standard tetrahedron, of volume $1/6$. The fourth physical point is strictly inside the triangle on the first three. A positive coefficient on it gives a strictly interior site in $A_k$. The boundary consists of the $3k$ lattice images on the three remaining edges. Hence $|A_k|=\binom{k+3}{3}$, $\tau(A_k)=2\binom{k+3}{3}-3k-2$, and the limiting normalized increment is $3/(\sqrt2\,6^{1/3})$.

## Sources and verification

Ruzsa established the additive rank-and-volume asymptotic for cardinality expansion, with effective terms. Barber–Erde–Keevash–Roberts proved vertex-boundary stability in the lattice. The planar conjecture's source records the occupied-boundary inequality and equality for homothetic saturated polygons. The argument here transfers these published inputs to the fixed-summand planar triangulation profile, its minimizing sequences, and the source conjecture. This is a written proof. Its quantitative profile and stability have not been kernel-verified.

The independent [rank-three example checker](../../checks/planar-triangulation/check_fixed_rank_three.py) uses exact signs in $\mathbb Q(\sqrt2)$ to verify the projected cardinalities, boundary sites, sumset and triangulation formulas for $k=1,\ldots,26$. For a check at consecutive cardinalities, write $S_k=\{(i,j,\ell)\in\mathbb Z_{\ge0}^3:i+j+\ell\le k\}$. Begin with $S_{k-1}$ and add a prefix of $S_k\setminus S_{k-1}$ in increasing lexicographic order of $(\ell,i)$. The checker tests every cardinality $1,\ldots,816$ this way, verifying that growth above $\binom{k+2}{2}$ lies between zero and $3(k+2)$. The last three printed ratios use decimal approximations of the exact formulas and illustrate their convergence. Run from the repository root with Python 3 and the standard library.

```sh
python3 checks/planar-triangulation/check_fixed_rank_three.py
```
