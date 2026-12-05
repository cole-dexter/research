# Minimum occupied projections of a saturated lattice polygon

Mathematical note for Cole Dexter and GPT 6.2 Astra. This applies the classical planar lattice-width theorem to the minimum-product direction proposed by Cole Dexter and Gemini (Antigravity) in [Directional mixed areas, canonical slices, and the one-sided envelope reduction](canonical-slice-and-envelope.md).

Let $\Lambda$ be a planar lattice. Write $S(P)=P\cap\Lambda$ for a lattice polygon, $w(P)$ for the minimum of $\max_P u-\min_P u$ over all primitive covectors $u\in\Lambda^*$, and $r_v(P)=|v(S(P))|-1$ for any nonzero real linear functional $v$. For a finite noncollinear set $X$, put $\tau(X)=2|X|-|\partial\operatorname{conv}(X)\cap X|-2$.

## Number of occupied levels

**Lemma.** For every two-dimensional lattice polygon $P$, every nonzero real projection satisfies $r_v(P)\ge w(P)$. Every primitive lattice-width direction has exactly $w(P)+1$ occupied levels, all consecutive. Consequently the least number of parallel lines covering $S(P)$ is $w(P)+1$.

Let $P^{(1)}$ be the convex hull of the interior lattice points. Castryck and Cools, Theorem 4, give $w(P)=w(P^{(1)})+2$ except when $P$ is unimodularly equivalent to $d\Sigma$ for $d\ge2$, where $w(P)=d$ and $\Sigma=\operatorname{conv}\{(0,0),(1,0),(0,1)\}$. They credit the independent formula of Lubbes and Schicho, Theorem 13. The conventions are $w(\varnothing)=-1$ and width zero for a point or a segment. Blekherman, Sinn, Smith and Velasco already identify the parallel-cover invariant with the planar lattice width in their introduction, p. 928. [Castryck–Cools, Theorem 4, p. 349](https://emis.de/ft/44013#page=5) · [Lubbes–Schicho](https://arxiv.org/abs/1102.0435) · [Blekherman–Sinn–Smith–Velasco, p. 928](https://ems.press/content/serial-article-files/32641#page=4)

Every lattice point of $P^{(1)}$ is interior to $P$. When $P^{(1)}$ is nonempty, its projections lie strictly between the two extrema of $v$ on $P$. Both extrema are attained by lattice vertices. Thus $r_v(P)\ge r_v(P^{(1)})+2$. Induct on the number of lattice points, using $r_v\ge0$ on a nonempty point or segment. If $P^{(1)}$ is empty and $P$ is nonexceptional, its width is one, and the two distinct extrema suffice. On the exceptional $d\Sigma$ at least one of the two coordinate edges has nonconstant projection, exhibiting $d+1$ distinct levels. This completes the lower bound. A primitive covector realizing the width has at most $w(P)+1$ integer levels between its extrema, so equality forces every level to occur.

## Pairs with a common width direction

Let $P,Q$ be full-dimensional polygons in a common lattice. Suppose a single primitive covector realizes the lattice width of both. Then
$$
 \min_{v\ne0} r_v(P)r_v(Q)=w(P)w(Q).
$$
Every minimizing $v$ has $r_v(P)=w(P)$ and $r_v(Q)=w(Q)$, since each factor has that lower bound and the common width direction attains both. This conclusion does not require the minimizing $v$ itself to realize either geometric width.

Suppose additionally that $S(P)+S(Q)=(P+Q)\cap\Lambda$. Writing $A=S(P)$, $B=S(Q)$, $r=r_v(P)$ and $s=r_v(Q)$, every product minimizer satisfies
$$
 \tau(A+B)\ \ge\ (1+s/r)\tau(A)+(1+r/s)\tau(B).
$$
Indeed, Pick's theorem gives twice the lattice-normalized area for each of these three $\tau$ values. Apply the planar directional Bonnesen bound to the common width covector, whose ratio is $w(Q)/w(P)=s/r$. One quick proof matches the cross-sections of $P$ and $Q$ at the same normalized height; lengths add in their Minkowski sum, and integration gives the displayed area inequality. The statement for nonhomothetic pairs uses saturation of the sum as well as of the two summands. [Directional Bonnesen inequalities and equality cases](https://arxiv.org/abs/1205.6154)

## All positively homothetic saturated pairs

Suppose $P,Q$ are positively homothetic full-dimensional lattice polygons. Up to lattice translations they are $nR,mR$ for one lattice polygon $R$ and positive integers $n,m$. To see this, the factor from $P$ to $Q$ is rational by comparing corresponding nonzero lattice edge coordinates. Write it as $m/n$ in lowest terms. All vertex differences of $P$ then belong to $n\Lambda$, giving the required lattice polygon after translating a lattice vertex to zero.

Write $w=w(R)$. All product minimizers satisfy $r=nw,\ s=mw$. Moreover
$$
 \tau(A+B)=(n+m)^2\tau(S(R))
           =(1+s/r)\tau(A)+(1+r/s)\tau(B).
$$
The common width covector is any width covector of $R$. To verify saturation of the sum, triangulate $R$ using all its lattice points. Each triangle is unimodular by Pick. Every point of $(n+m)R\cap\Lambda$ lies in a dilated such triangle, where its three barycentric multiplicities are nonnegative integers summing to $n+m$. Group $n$ of the corresponding vertices on one side and $m$ on the other. This gives the decomposition into lattice points of $nR$ and $mR$. Pick then gives the stated quadratic scaling.

**Which directions minimize?** If $\max(n,m)\ge2$, they are exactly the rays of lattice-width covectors for $R$, allowing both signs. For such a minimizing $v$, put $T=v(S(R))$ and choose $k=\max(n,m)$. The inclusions $kT\subseteq v(S(kR))$ and $|T|\ge w+1$ yield
$$
 kw+1=|v(S(kR))|\ge|kT|\ge k(|T|-1)+1\ge kw+1 .
$$
The finite nonempty real-set inequality $|U+V|\ge|U|+|V|-1$ follows by taking any strictly increasing lattice path through the array of ordered sums. Its equality here forces $|2T|=2|T|-1$. For any two adjacent gaps of $T$, two monotone paths through the sum array can be chosen to differ only in the two possible middle entries of a corresponding unit square. Each full path exhausts $2T$ when equality holds, so the middle entries agree. Hence all adjacent gaps are equal and $T$ is an arithmetic progression. The differences of $S(R)$ generate $\Lambda$ because $R$ contains a unimodular triangle. The positive common difference of $T$ therefore generates the image $v(\Lambda)$, so $v$ is proportional to a primitive covector of width $|T|-1=w$.

For $n=m=1$ the last classification can fail although the directional equality always holds. In $R=\operatorname{conv}\{(0,0),(2,1),(1,2)\}$ the fourth lattice point is $(1,1)$. Its lattice width is two. The covector $v(x,y)=2y-x$ realizes three occupied levels $\{0,1,3\}$ and hence minimizes the product, while its geometric width is three. These results settle the saturated homothetic case of the proposed direction rule and leave the arbitrary point-set case open.
