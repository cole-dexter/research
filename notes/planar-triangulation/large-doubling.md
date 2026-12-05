# Large doubling of one summand in the planar triangulation conjecture

Technical note · Cole Dexter and GPT 6.2 Astra · December 2, 2026

Let $A,B\subset\mathbb R^2$ be finite noncollinear sets. Write $I(X)=|X\cap\operatorname{int}\operatorname{conv}(X)|$ and $\tau(X)=|X|+I(X)-2$, the common number of triangles in triangulations with vertex set $X$. Write $k=|B|$ and $M=|B+B|$.

**Theorem.** Suppose $M^3\ge 1024 k^5$ and $M\ge 2^{23}k$. Then every finite noncollinear $A$ satisfies
\[
 \sqrt{\tau(A+B)}>\sqrt{\tau(A)}+\sqrt{\tau(B)}.
\]
In particular $M\ge256 k^{5/3}$ suffices at every $k$, and $M\ge11 k^{5/3}$ suffices for all sufficiently large $k$. The first single condition implies $k\ge256^3$ from $M\le k^2$, hence $M/k\ge 256^3$. These constants were chosen for simple comparisons. The exponent $5/3$ is a sufficient condition. It has no demonstrated optimality. The target is Conjecture 1 of Böröczky, Matolcsi, Ruzsa, Santos and Serra. [Original paper](https://doi.org/10.1007/s00454-019-00131-9)

We first prove a form with directly testable, often weaker, assumptions. Require
\[
 M^3\ge1024 k^5,\qquad D=|h(B)+h(B)|\ge128k
 \tag{1}
\]
for at least one nonzero real linear functional $h$ taking the same value on two distinct sites of $B$. Adding a constant to $h$ preserves both conditions. In (1), $M\le k^2$ implies $k\ge1024$ and $M/k\ge1024$.

## The three companion sizes

Write $C=A+B, n=|A|, i=I(A), j=I(B), g=|C|-n$, and let $\Delta=\tau(C)-\tau(A)=g+I(C)-i$. We have $I(C)\ge i$, since an interior point of the first hull remains interior upon adding any point of the second. If $j>0$, all of $A+(B\cap\operatorname{int}\operatorname{conv}B)$ is interior to the sum hull, so $I(C)\ge n+j-1$. This uses the ordered sumset inequality $|U+V|\ge |U|+|V|-1$, obtained by ordering both sets by a generic linear functional and taking an increasing path. There are at least three occupied boundary sites in each hull, so $n-i\ge3$, $\tau(A)<2n$, and $\tau(B)<2k$. In particular
\[
 2\sqrt{\tau(A)\tau(B)}<4\sqrt{kn}.
 \tag{2}
\]

**Small companions, $n<16k^2/M$.** Fix the first two sites of $A$ in a generic increasing linear order and write $w\ne0$ for their difference. Partition $B$ into its $c$ maximal consecutive step-$w$ chains. A chain has one last point, hence $c=|(B+w)\setminus B|$. Two chains of lengths $p,q$ have at most $p+q-1$ distinct sums. Adding these upper bounds over all unordered pairs of chains, including equal pairs, gives
\[
 M\le(c+1)k-c(c+1)/2\le(c+1)k.
\]
The first two translates of $B$ cover $k+c$ sites. Every later translate supplies a fresh maximum in the generic order. Consequently $g\ge k+c-2\ge k+M/k-3$. When $j=0$, this gives $\Delta-\tau(B)\ge M/k-1$; when $j>0$, use $I(C)-i\ge n-i+j-1\ge j+2$ and obtain the larger bound $M/k+1$. Finally
\[
 4\sqrt{kn}<16k^{3/2}/\sqrt M
 \le M/(2k)<M/k-1,
\]
where the middle inequality is precisely $M^3\ge1024k^5$. This proves the target by (2).

**Intermediate companions, $16k^2/M\le n\le9k$.** Plünnecke's inequality gives
\[
 |U+T|\ge\sqrt{|U|\,|T+T|}
 \tag{3}
\]
for finite nonempty subsets of an abelian group. Indeed, writing $K=|U+T|/|U|$, there is a nonempty $U'\subseteq U$ with $|U'+T+T|\le K^2|U'|$. A single translate of $T+T$ is contained in that sum. In particular $g\ge\sqrt{nM}-n$. Since $\sqrt n+4\sqrt k\le7\sqrt k\le\sqrt M/2$, we obtain
\[
 g-4\sqrt{kn}\ge\tfrac12\sqrt{nM}\ge2k>\tau(B).
\]
This proves the middle range by (2). [Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507)

**Large companions, $n\ge9k$.** Set $T=h(B)$ and $s=\lfloor D/9\rfloor\ge1$. For any nonempty set $U\subset\mathbb R$ of cardinality $u\le s$, equation (3) gives $|U+T|-u\ge 2u$, since $D\ge9s$. For $u>s$, take the least $s$ elements of $U$. Each other element, appended in increasing order, supplies at least one new maximum to the sumset. Thus for every finite $U$, including $U=\varnothing$,
\[
 |U+T|-u\ge 2\min(u,s).
 \tag{4}
\]

Choose horizontal coordinates along the kernel of $h$. On every occupied height, replace each fiber of $A$ and $B$ by the initial horizontal integer interval of the same size. The sumsets of such intervals all start at zero. So the compressed output at a height has cardinality the maximum of the quantities $p+q-1$ over contributing fiber pairs, and the original output has at least that many sites by the ordered sumset inequality. Write $g_*\le g$ for the resulting growth. At each horizontal integer coordinate $v\ge0$, let $U_v$ be the heights occupied by compressed $A$, $u_v=|U_v|$, and let $c_v$ be the number of output heights at that coordinate minus $u_v$. At coordinate zero, compressed $B$ has all heights $T$, so (4) gives $c_v\ge2\min(u_v,s)\ge0$ and $\sum_v c_v=g_*$. A doubled height $t_0$ of $B$ remains at horizontal coordinate one in the compression. Hence the output at $v+1$ contains $U_v+t_0$, so $c_{v+1}\ge u_v-u_{v+1}$. Telescoping, including the first empty input layer, gives $g_*\ge\max_v u_v$.

If $g_*<s$, all $u_v<s$ and $g\ge g_*\ge2n\ge6\sqrt{kn}$. Otherwise $u_v\le(g_*/s)\min(u_v,s)$, hence
\[
 g^2\ge g_*^2\ge2s n\ge (2D/9-2)n\ge 25kn.
\]
Here $D\ge128k$ and $k\ge1$. For $n\ge9k$, $2k+4\sqrt{kn}\le(4+2/3)\sqrt{kn}<5\sqrt{kn}$. This completes the proof under (1).

## A direction detected by the doubling set

For each (unoriented) direction determined by two distinct points of $B$, use a height with that direction as kernel. Let $m$ be the number of such directions, and $D_0$ the largest number of occupied parallel lines for $Y=B+B$ among them. By linearity the latter is exactly the largest $D$ above. Ungar's theorem gives $m\ge2\lfloor k/2\rfloor$ for $k\ge4$. This lower bound is $k$ for even $k$ and $k-1$ for odd $k$. The odd bound also follows by retaining a noncollinear subset of size $k-1$. [Ungar, JCTA 33 (1982), 343–347](https://doi.org/10.1016/0097-3165(82)90045-0)

Here is the Szemerédi–Trotter crossing argument with explicit constants. For $m\ge8$,
\[
 D_0\ge\min\{M/2,\sqrt{mM}/16\}.
 \tag{5}
\]
Suppose $D_0<M/2$. Draw an edge between each pair of successive points of $Y$ on each of the occupied lines in the $m$ directions. Distinct points specify a unique line, so the graph is simple. There are $M$ vertices, $\ell\le mD_0$ occupied lines in total, and $e=mM-\ell\ge mM/2\ge4M$ edges. Every pair of supporting lines contributes at most one proper crossing pair of edges, so the number $X$ of pairs of crossing edges is at most $\ell^2/2$, also in the presence of concurrency. No drawn segment has an internal graph vertex. The short proof of the crossing lemma is useful here. Deleting at most one edge per crossing makes a simple planar graph, giving $X\ge e-3M$. Retain vertices independently with probability $p=4M/e\le1$. Crossing pairs have four distinct endpoints; linearity of expectation gives $p^4X\ge p^2e-3pM$ and hence $X\ge e^3/(64 M^2)$. Substituting the edge and line counts proves (5). This is the standard crossing-number proof of the planar incidence bound. [Székely, *Crossing numbers and hard Erdős problems in discrete geometry* (1997)](https://doi.org/10.1017/S0963548397002976)

Under $M\ge2^{23}k$, the first term of (5) exceeds $128k$ and the second is at least $128k$, since $m\ge k-1\ge k/2$. Thus some collision direction meets (1). This proves the theorem.

## A rational-rank-two family with short affine relations

Take a triangle with vertices $(0,0),(10,0),(0,3^r)$ and add $(5,3^a)$ for $0\le a<r$. Every added site lies strictly inside the triangle since $3^{r-1}<3^r/2$. This family has $k=r+3$, difference rank two, and for $r\ge3$ the affine relation $4(5,3)=3(5,1)+(5,9)$ of positive mass four. The unordered sums of the $r$ interior sites with repetitions have mutually distinct heights by base-three expansion. Thus $M\ge r(r+1)/2$ and the theorem applies for all sufficiently large $r$. It applies even to companions much larger than $r$ and to arbitrarily many interior points on both sides. The previous no-short-affine-relation hypothesis on this $B$ fails as soon as $|A|\ge4$. The previous absolute rational-rank criterion likewise gives no such conclusion in rank two.

The source paper treats equal convex hulls, sets differing by one site, three sites, and the case that both sets are all boundary. Earlier unique-representation results concern collisions in $A+B$, a different hypothesis from the cardinality of $B+B$ alone. We use the classical sumset, direction and incidence theorems in their cited forms. This note concerns the implication for the triangulation conjecture. It does not assert a resolution for summands below the threshold or an exhaustive priority claim. [Böröczky–Hoffman](https://arxiv.org/abs/1311.0531) · [Source conjecture](https://arxiv.org/abs/1812.04117) · [Prior no-short-relation proof](https://github.com/cole-dexter/research/blob/1de7aa65836b243d0ec3876adab68c4260c17b10/notes/planar-triangulation/independent-summand.md)
