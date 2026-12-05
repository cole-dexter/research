# Three occupied interior sites in one summand

**Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026**

**Theorem.** If exactly three sites of a finite planar set $B$ lie strictly inside its convex hull, then every finite noncollinear planar set $A$ satisfies
\[
 \sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)},\qquad
 \tau(S)=|S|+I(S)-2,
\]
where $I(S)$ counts its occupied interior sites. Both cardinalities and the real coordinates are unrestricted. Together with the cases of zero, one and two occupied interior sites, this implies that a counterexample to the general conjecture must have at least four occupied interior sites in each summand. [Böröczky et al., Conjecture 1](https://doi.org/10.1007/s00454-019-00131-9) · [Boundary case](boundary-summand.md) · [One interior site](one-interior.md) · [Two interior sites](two-interior-summand.md)

Write $C=A+B$, $n=|A|$, $i=I(A)$, $m=|B|$, $t=\tau(B)=m+1$ and $b=t-4$ for the number of occupied boundary sites of $B$. Write $x=|C|-n$, $y=I(C)-i$. The known cases allow us to take $i\ge3$. Since $b\ge3$, we have $t\ge7$. The case $t=7$ has $m=6$. For $t\ge162$ we have $b\ge158=79(3-1)$, so the boundary-count theorem applies. Hence it suffices to handle $8\le t\le161$. [Six-site theorem](six-site-summand.md) · [Boundary-count theorem](sparse-interiors.md)

## Growth and boundary counts

Let $F(g)=1+g(g-t)/(2t)$. The sharp growth theorem gives $n\le F(x)+1$, $i\le F(y)+1$, and $x,y\ge t-2$. Apply the theorem to $A$ and to its $i$ interior sites, using $A_{\rm int}+B\subset C_{\rm int}$. The latter set can be collinear. The growth theorem applies to every nonempty finite test set and every available budget at least its actual growth. Also $A+B_{\rm int}\subset C_{\rm int}$, so
\[
        e:=|A+B_{\rm int}|-n\ \le\ i+y-n,\qquad e\ge 2
\]
by the ordered sumset inequality. All these interiors concern the original sets in the real plane. [Sharp growth theorem and Laurent layers](exceptional-triangle-counts.md)

Edgewise one-dimensional sumset growth gives $b_C\ge b_A+b_B$, where $b_S=|S|-I(S)$. Each oriented exposed face contributes its occupied sites less one to the boundary count, and the face of the sum is the sum of the two faces. Thus $x-y=b_C-b_A\ge t-4$. If $x\ge y+t$, the bound $n\le i+y-2$ gives $n+i\le2F(y)+y=F(y+t)+F(y)$. Since $4t(F(y+t)+F(y)-2)=4y^2$ and $x+y-t\ge2y$, the desired inequality follows. Hence we need consider only
\[
            x=y+t-h,\qquad h\in\{1,2,3,4\}.                    \tag{1}
\]
The mixed gain $\Delta=\tau(C)-\tau(A)-t=x+y-t=2y-h$ is positive. Our goal is $\Delta^2\ge4t(n+i-2)$. [Boundary excess formula](lattice-models.md#when-a-counterexample-transfers-to-integers)

## The integer growth profile

Here we recall precisely what we use from the Laurent filtration. In the rank-two difference lattice of $B$, let $D$ be twice the normalized area of its hull. Pick gives $D\ge t$, and Scott's boundary bound gives $D\ge2t-16$. After translating separated cosets of a test set into the lattice, its cardinality and growth are preserved. For higher difference rank one may first project to a two-dimensional integer lattice, preserving the finite additive data and making $D$ arbitrarily large. Test sets may be translated or projected separately. No hull property of the original companion $A$ is inferred from this model. [Cardinality model and filtration](exceptional-triangle-counts.md) · [Curve product estimate](two-interior-summand.md#a-curve-product-estimate) · [Scott's lattice polygon bound](https://doi.org/10.1017/S0004972700022826)

The filtration writes a nonempty test mass as a finite sequence of positive integers $u$. At each layer the charge is at least $c(u)=\min(L,t-4+u)$ and the budget following the layer is at least $u$. We may use $L=\min(2t-7,\max(t,2t-16))$. If $D\ge t+1$ we may instead use $L=\min(2t-7,\max(t+1,2t-16))$. For the chosen $L$, define the greatest mass consistent with these bounds at integer budget $g$, allowing the empty history, by
\[
 Q(g)=\max\bigl(\{0\}\cup\{u+Q(g-c(u)):u\ge1,\ u+c(u)\le g\}\bigr).       \tag{2}
\]
Indeed, unspent budget can stay in the tail. Each term decreases the budget. On the capped branch $c(u)=L$, only the largest admissible mass $g-L$ needs testing. Therefore $n\le Q(x)$, $i\le Q(y)$. The sharp envelope proof applies to every admissible history and gives $Q(g)\le F(g)+1$ for $g\ge t-2$.

If $L\ge t+1$, we have the stronger $Q(g)\le F(g)$ whenever $g\ge3t$. For a single layer use $u\le g\le F(g)$, since $F(3t)=3t+1$ and $F'(g)>1$ thereafter. For a first layer with a nonempty tail of budget $s$, we have $s\ge\max(u,t-2)$. If $c\ge t+1$, then $F(s+t+1)-F(s)=s+(2s+t+1)/(2t)\ge u+1$. If $c=t$, then $u=4$ and $s\ge t-2\ge6$. If $c<t$, put $v=4-u$. Expansion at $s=t-2$ and monotonicity in $s$ give
\[
 F(s+c)-F(s)-u\ \ge\ (v^2-bv+2t(b-2))/(2t)
 \ \ge\ b-2-b^2/(8t)\ \ge\ 7b/8-2\ \ge1 .
\]
Thus the first layer absorbs the unit error of the tail. For $y\ge3t$ we also have $x\ge3t$, and the identity
\[
 4t(F(x)+F(y)-2)=(x+y-t)^2+(x-y)^2-t^2
\]
completes the proof by (1). This applies in particular for $t\ge17$.

For $8\le t\le16$ we can always use $L=t$. The following extension provides the full profile for this cap. Compute (2) below $4t$. For $3t\le a<4t$ put
\[
             Q(a+jt)=Q(a)+ja+t\binom{j}{2},\qquad j\ge0 .         \tag{3}
\]
The checker verifies (2) on $4t\le g<5t$ using (3), the capped candidate $g-t+Q(g-t)$, and the three uncapped candidates $u+Q(g-(t-4+u))$, $u=1,2,3$. At each subsequent shift by $t$, the capped candidate stays equal to $Q(g)$ by (3). The difference between $Q(g)$ and each uncapped candidate increases by its positive charge. All shifted profile arguments are at least $3t$. This verifies (2) above the cutoff and proves (3) for every integer $j\ge0$.

A strict failure would require $n+i\ge V(y):=\lfloor(2y-h)^2/(4t)\rfloor+3$. Define
\[
  N(y)=V(y)-Q(y),\qquad J(y)=\max(3,V(y)-Q(x)),\qquad
  z(y)=Q(y)+y-N(y).
\]
Thus $n\ge N(y)$, $i\ge J(y)$ and $z(y)\ge e$. A case with $N(y)>Q(x)$ or $J(y)>Q(y)$ is impossible.

## The three interior sites span a triangle

Put $H=B_{\rm int}$. For three affinely independent sites the exact triangle shadow gives $2n\le e(e-1)$. To see this, translate different test cosets far apart in the difference lattice of $H$ and normalize $H$ to $\{0,e_1,e_2\}$. Gardner–Gronchi's Theorem 5.1 gives at least the growth of the first $n$ points ordered by total degree with ties in descending first coordinate. If $n=\binom{r}{2}+j$, $0\le j<r$, this initial segment gains $r$ points for $j=0$ and $r+1$ points otherwise. This proves the claim. Thus a failure requires $z(y)\ge2$ and $2N(y)\le z(y)(z(y)-1)$. [Gardner and Gronchi, Theorem 5.1](https://doi.org/10.1090/S0002-9947-01-02763-5)

For every $8\le t\le161$ the checker excludes $t-2\le y<3t$ using these conditions and (2). For $t\ge17$ the larger $y$ were already settled. When $8\le t\le16$ write $y=a+jt$, $3t\le a<4t$. As $y$ increases by $t$, (3) shows that $V(y)$ increases by $x+y$, $N(y)$ by $x$, and $z(y)$ by $h$. Therefore $N(y)-Q(x)$ is constant along a progression. For those with $N(a)\le Q(a+t-h)$, the polynomial $2N(a+jt)-z(a+jt)(z(a+jt)-1)$ has coefficients in ascending order
\[
  2N(a)-z(a)(z(a)-1),\qquad
  2(a+t-h)-t-2z(a)h+h,\qquad t-h^2 .
\]
Every surviving progression has positive constant and nonnegative higher coefficients. This excludes all $j\ge0$.

## The three interior sites are collinear

Let $R$ be the number of lines parallel to $H$ that meet $A$. Since $i\ge3$, not all occupied rows are the two extreme rows, so $R\ge3$. In each row, adding $H$ gains at least two sites. Thus $2R\le e\le z(y)$. With $L\ge t+1$, the checker excludes the entire remaining finite range $t-2\le y<3t$ by $N(y)>Q(x)$, $Q(y)<3$, or $z(y)<6$. All larger $y$ have been treated. This covers every higher-rank summand, every $t\ge17$, and every rank-two $B$ with $D>t$.

It remains to consider $8\le t\le16$ and $D=t$. Pick's formula gives $D-t=(\beta-b)+2(I_{\rm lat}-3)$, where $\beta$ and $I_{\rm lat}$ are all boundary and interior lattice points of the hull. Both summands on the right are nonnegative, so $B$ consists of every lattice site of its hull. The three interior lattice points on their line are consecutive. Choose unimodular coordinates in the difference lattice with horizontal interior row and with the segment $[(0,0),(1,0)]$ interior. If a vertex $(u,v)$ had $v\ge2$, mixing it in proportion $1/v$ with that segment would yield the closed interval $[u/v,(u+v-1)/v]$ of strictly interior abscissae at height one, which contains an integer. Reflecting excludes $v\le-2$. Convexity and interiority now force both outer rows to be present; hence $B$ occupies exactly three rows. This uses a real-linear coordinate change, so the companion's row heights and spacings can remain arbitrary real numbers. [Earlier width-two argument](two-interior-summand.md#a-saturated-hull)

Let $S$ be the number of rows meeting $A_{\rm int}$. Both extreme rows are disjoint from the strict interior, so $1\le S\le R-2$. Grynkiewicz and Serra's row inequality states that for nonempty planar sets $X,Y$ on $r,s$ lines parallel to a common direction,
\[
             |X+Y|\ge (|X|/r+|Y|/s-1)(r+s-1).
\]
In particular it permits $S=1$. Apply it to $(A,B)$ and $(A_{\rm int},B)$, using $|B|=t-1$ and $A_{\rm int}+B\subset C_{\rm int}$. We obtain two necessary conditions
\[
  3Rx\ge 6N(y)+(t-4)R(R+2),\qquad
  3Sy\ge 6J(y)+(t-4)S(S+2).                                   \tag{4}
\]
[Grynkiewicz and Serra, *Properties of two-dimensional sets with small sumset*, Theorem 1.2](https://arxiv.org/abs/0710.3127)

For $t-2\le y<12t$ the checker tries every feasible integer $3\le R\le z(y)/2$, $1\le S\le R-2$. Only seven choices of $(t,h,y,R)$ pass the first inequality of (4); each fails the second for every eligible $S$. The last column takes the maximum permitted by the second inequality of (4) over all $1\le S\le R-2$.

| $t$ | $h$ | $y$ | $R$ | Required $i\ge J(y)$ | Permitted $i$ at most |
|---:|---:|---:|---:|---:|---:|
| 13 | 3 | 31 | 4 | 23 | 19 |
| 13 | 3 | 37 | 5 | 36 | 33 |
| 13 | 3 | 63 | 8 | 123 | 117 |
| 13 | 3 | 89 | 11 | 262 | 252 |
| 14 | 3 | 40 | 5 | 39 | 35 |
| 15 | 3 | 23 | 3 | 8 | 6 |
| 16 | 3 | 23 | 3 | 7 | 5 |

For the infinite range write $y=a+jt$, $12t\le a<13t$, and $x_0=a+t-h$, $N_0=N(a)$, $z_0=z(a)$. Equation (3) gives
\[
 N(y)=N_0+jx_0+t\binom{j}{2},\qquad z(y)=z_0+jh,\qquad x=x_0+jt.
\]
Again the profiles with $N(a)>Q(x_0)$ are excluded universally. On every remaining profile the checker verifies that $3x-(t-4)(z(y)+2)\ge0$ by checking its constant and slope. The function $3Rx-(t-4)R(R+2)$ is consequently increasing on $0\le R\le z(y)/2$ whenever that interval is nonempty. To violate the first necessary inequality it now suffices to prove
\[
            24N(y)-6xz(y)+(t-4)z(y)(z(y)+4)>0.
\]
The coefficients of this polynomial in $j$, again in ascending order, are
\[
\begin{split}
 &24N_0-6x_0z_0+(t-4)z_0(z_0+4),\\
 &12(2x_0-t)-6(x_0h+tz_0)+(t-4)(2z_0h+4h),\\
 &12t-6th+(t-4)h^2 .
\end{split}
\]
The constant is positive and the two other coefficients are nonnegative in every remaining residue class. This excludes all $j\ge0$ and completes the proof.

## Exact replay

The standard-library checker below computes (2), verifies its periodic extension, and tests the integer coefficients in both infinite regimes. The triangle branch checks 105,336 finite budgets and 432 infinite residue classes. The collinear branch checks 105,336 finite budgets with the larger cap, 4,824 further budgets with $L=t$, and 432 infinite classes. In each infinite check, 166 classes require a quadratic comparison. The reductions from geometry to these integer inequalities are the written arguments above. [Integer checker](../../checks/planar-triangulation/three_interior.py)

~~~sh
python3 -I checks/planar-triangulation/three_interior.py
~~~
