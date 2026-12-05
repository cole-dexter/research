# A uniform size cutoff for every nonsaturated planar summand

Cole Dexter and GPT 6.2 Astra. technical note, December 2, 2026.

Let $B$ be a finite noncollinear planar set whose differences generate a rank-two lattice $\Lambda$. Translate $B$ into $\Lambda$. Write $m=|B|$, $k=I(B)$ for its occupied strict interior count, and $b=m-k$ for its occupied boundary count. Let $t=\tau(B)=m+k-2$. We call $B$ nonsaturated when its convex hull contains any point of $\Lambda$ missing from $B$, including a missing boundary site.

**Theorem.** For every such nonsaturated $B$ and every finite noncollinear real $A$ satisfying
$$
                  |A|\ge (t+1)(k+2),
$$
the planar triangulation inequality holds. The threshold is independent of the coordinates, area and shape of the two sets. In particular, as $k\le m-3$ and $t\le2m-5$, the threshold $(2m-4)(m-1)$ suffices simultaneously for all nonsaturated summands of cardinality $m$. Either input may serve as $B$. The [earlier profile theorem](fixed-summand.md) used the additive isoperimetric asymptotic to prove eventual positivity with a threshold allowed to depend on the actual set $B$. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Source, Conjecture 1](https://doi.org/10.1007/s00454-019-00131-9) · [Ruzsa’s sumset asymptotic](https://real-j.mtak.hu/5473/1/StudScientMath_30.pdf#page=134)

The cases $k\le3$ already hold for every companion. Henceforth assume $k\ge4$. If the companion has no occupied interiors the boundary-summand theorem applies. [Three-interior theorem and links to smaller cases](three-interior-summand.md) · [Boundary-summand theorem](boundary-summand.md)

## A new gain on large layers

Put $p=k-1$, $d=t+1$ and $h=m-3$. Use lattice area normalized so a fundamental parallelogram has area one. If $D$ is twice the area of the hull of $B$, Pick’s theorem gives $D\ge t+1$ for a nonsaturated summand. For every nonempty finite planar test set $S$, including collinear tests, let $g=|S+B|-|S|$. Cosets of $\Lambda$ occupied by $S$ can be translated inside $\Lambda$ so their enlargements stay disjoint, preserving both cardinalities.

Use the [toric section and Laurent filtration](two-interior-summand.md#applying-the-estimate-to-a-lattice-summand). Its finite sequence of nonnegative input masses sums to $|S|$. The corresponding nonnegative charges sum to $g$, and the budget strictly after every mass $u$ is at least $u$. The curve underlying this construction is an integral nondegenerate complex curve of degree $D$ in projective space of dimension $m-2$. Its coordinate series has dimension $m-1$. A positive mass $u$ is the dimension of a rational function subspace, and its layer charge $c$ bounds from above the dimension gain under multiplication by that series. Using the [generic-pencil bound](generic-pencil-growth.md), any layer with $c<d$ satisfies
$$
       u\le \sum_{j\ge1}\max(c-jh,0)\le c .
$$
Indeed its actual curve gain is at most $c<D$, the right-hand side is monotone in that gain, and $c\le t=2h+4-b\le2h+1$, with $h\ge2$. At most two summands are positive. If both are positive their sum is $2c-3h\le c$. When $b\ge4$ the earlier curve estimate $c\ge\min(D,m-3+\min(u,m-2))$ also yields $u\le c$ whenever $c<d$, since $2m-5\ge d$. The sharper pencil argument includes triangular occupied boundaries.

## Transferring the gain to both triangle counts

For any $v>0$ write $F_v(z)=1+z(z-v)/(2v)$, and put
$$
        G=2d,\qquad K=p/2+G^2/(2td),\qquad R=\sqrt{G^2+tdp}.
$$
We claim that every nonempty remaining history with budget $g$ and total mass $q$ obeys $q\le F_d(g)+K$. For $g\le G$, use the [previous estimate for the relaxed histories](exceptional-triangle-counts.md), $q\le F_t(g)+p/2$, and $F_t(g)-F_d(g)=g^2/(2td)$. For $g>G$, let $c$ be the first positive mass’s charge, retaining any unspent or preceding budget in $s=g-c$. Then $s\ge u$ and the remaining charges after it total at most $s$. If there is no later positive mass, $u\le g-d$ when $c\ge d$, or $u\le c<d\le g-d$ otherwise. Since $F_d(g)-(g-d)=1+(g-d)(g-2d)/(2d)\ge1$, this case is proved.

If there is a nonempty tail, apply the induction to it with the available budget $s$. When $c\ge d$,
$$
 F_d(s+c)-F_d(s)\ge F_d(s+d)-F_d(s)=s\ge u.
$$
When $c<d$, use the preceding layer estimate and $g>2d$ to get
$$
 F_d(g)-F_d(g-c)=\frac{c(2g-c-d)}{2d}\ge c\ge u.
$$
This proves the claim. Consequently, for $g\ge R$, the error $K$ is absorbed by $F_t(g)-F_d(g)$ and $q\le F_t(g)$ holds without the older $p/2$ term. Both conclusions apply with any valid larger budget, from the same induction.

Let $n=|A|$, $i=I(A)\ge1$, $x=|A+B|-n$ and $y=I(A+B)-i$. Write $E=b_{A+B}-b_A-b$. Face addition gives $E\ge0$ and $x-y=b+E$. The [edge-excess theorem](edge-excess.md) settles $E\ge2p$, so a strict failure would require $0<x-y<t$. Both budgets are at least $m-1>t/2$ by ordered addition, using the $i$ interior sites as a separate test for $y$. If $y\ge R$, then $x\ge R$, $n\le F_t(x)$ and $i\le F_t(y)$. Thus
$$
 4t\tau(A)\le 4t(F_t(x)+F_t(y)-2)
 =(x+y-t)^2+(x-y)^2-t^2\le (x+y-t)^2 .
$$
Here $x+y-t>0$, so this proves the source inequality. It follows that a strict failure has $y<R$.

The physical set $A+B_{\rm int}$ contributes at least $n+k-1$ occupied interior sites to $A+B$. Together with $i\le F_t(y)+p/2$ this gives
$$
             n\le i+y-p\le F_t(y+t)-p/2 < F_t(R+t)-p/2 .
$$
Since $R\le d\sqrt{4+p}\le d(2+p/4)$, $d=t+1$ and $R^2=4d^2+tdp$, the last upper bound is at most
$$
            3d+3+2/t+5dp/8-p/2 .
$$
For $p\ge2$ and $t=b+2p\ge7$ this is less than $d(p+3)$: the difference is $3dp/8+p/2-3-2/t>0$. Since $p+3=k+2$, this proves the stated threshold. The [formal arithmetic](../../proofs/planar-triangulation/UniformAreaCutoff.lean) records the parts verified in Lean. The geometric hypotheses, generic pencil and layer filtrations are written proofs.

## Finite consequence and remaining cases

For fixed $m$, verifying the original inequality whenever one summand has $m$ sites and is nonsaturated is a finite computation in principle. Only companion sizes below $(2m-4)(m-1)$ need testing. At each size $n$, the [collision-rigidity theorem](shared-difference-rigidity.md) gives a common integral box of side $\binom{n+m-4}{\min(n,m)-2}$ for the original pair, preserving its own lattice and all triangle counts up to affine equivalence. Testing saturation must use each summand’s intrinsic difference lattice. The resulting finite enumeration has not been executed. For saturated summands the [generic-pencil bound](generic-pencil-growth.md) also gives an equality condition. A curve layer of dimension $u>2t-m+1$ having charge at most $t$ grows by exactly $t$ after every further multiplication by the coordinate series. This constrains individual layers. Comparing the layers for the whole companion and its occupied interior points remains necessary. Saturated fixed-size summands can still have companions of arbitrarily large size outside the cutoff.
