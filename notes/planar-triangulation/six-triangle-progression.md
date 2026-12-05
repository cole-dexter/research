# The determinant-seven triangle with collinear interior points

proof · Cole Dexter and GPT 6.2 Astra · December 2, 2026

Let $B$ have vertices $(0,0),(1,0),(2,7)$ and interior sites $(1,1),(1,2),(1,3)$. Then for every finite noncollinear real planar set $A$,
\[
  \sqrt{\tau(A+B)}\ge \sqrt{\tau(A)}+\sqrt7 .
\]
Here $\tau(A)=|A|+I(A)-2$ and $I$ counts the occupied interior sites. The proof uses total and interior counts together. The sets $P,V$ below consist of real heights.

## Simultaneous fibers

Use the usual vertical coordinate as height. The heights of $B$ are $T=\{0,1,2,3,7\}$, its interior heights are $R=\{1,2,3\}$, and height zero has two sites. Replace every nonempty horizontal fiber of a finite set by the integer interval beginning at horizontal coordinate zero and of the same cardinality. Perform this separately for $A,A_{\mathrm{int}},C=A+B,C_{\mathrm{int}}$. At each horizontal integer coordinate $j\ge0$, write $P_j,V_j,P'_j,V'_j$ for the resulting sets of occupied heights respectively. In particular $V_j\subseteq P_j$.

The compressed sum fiber at each height contains the initial interval corresponding to each contributing pair of compressed input fibers: before compression, the sum of fiber sets of sizes $p,q$ has at least $p+q-1$ sites. Also $C_{\mathrm{int}}$ contains both $A_{\mathrm{int}}+B$ and $A+B_{\mathrm{int}}$. We consequently have the four inclusions
\[
 P'_j\supseteq P_j+T,\quad V'_j\supseteq(V_j+T)\cup(P_j+R),\quad
 P'_{j+1}\supseteq P_j,\quad V'_{j+1}\supseteq V_j.
 \tag{1}
\]
The last two use the repeated height zero. Set $w_j=|P_j|+|V_j|$, $c_j=|P'_j|+|V'_j|-w_j$, and $g_j=\sum_{l\ge j}c_l$. All charges are nonnegative because $0\in T$. All sums are finite. Telescoping the last two inclusions in (1) gives $g_{j+1}\ge w_j$. Notice the exact identity
\[
 g_{j+1}-w_j=\sum_{l\ge j+1}
 \big[(|P'_l|-|P_{l-1}|)+(|V'_l|-|V_{l-1}|)\big].
 \tag{2}
\]
In particular, equality forces both inclusions to be equalities at every subsequent coordinate. Write $g=g_0=\tau(C)-\tau(A)$ and $N=\sum_j w_j=\tau(A)+2$.

## The cost of a pair of height sets

For nonempty $P$ and $V\subseteq P$, put $p=|P|,q=|V|,w=p+q$ and
\[
 c(P,V)=|P+T|+|(V+T)\cup(P+R)|-w.
\]
Then $c(P,V)\ge K(w)$ where
\[
 K(1),\ldots,K(8)=7,8,9,10,11,12,13,13,\qquad K(w)=14\quad(w\ge9).
 \tag{3}
\]
At masses 3, 4, 5 the respective unique pairs attaining the bound, up to translation, are
\[
 (\{0,1\},\{1\}),\quad(\{0,1\},\{0,1\}),\quad
 (\{0,1,2\},\{1,2\}).
 \tag{4}
\]

Here are the reduction and the exhaustive search boundaries for (3)–(4). The one-set gain $|U+T|-|U|$ is at least $h(u)=4,5,6,7,7,\ldots$ for $u=1,2,\ldots$, and $h(0)=0$. For $u\le4$ this follows by the same finite gap enumeration described below; for all larger sizes append sites after the least four, obtaining at least one new maximum per site. When $U$ meets at least two cosets of $\mathbb Z$, each nonempty coset gains at least four. For nested $P,V$ the bound
\[
 c(P,V)\ge h(p)+\max(h(q),p+2-q)
 \tag{5}
\]
uses the one-dimensional ordered sumset bound for $P+R$. Every nonempty $P$ costs at least seven. Different integer cosets contribute disjointly to both outputs, so a cost below 14 forces one coset. In a common coset translate to integers of minimum zero. If $q\ge4$ or $p-q\ge5$ this cost is at least 14 by (5). These two alternatives cover $w\ge11$. To test $w\le10$ for a cost below 14 one therefore needs only $p\le7$. Every successive positive gap in $P$ can be replaced by its minimum with 7, moving the corresponding members of $V$ with it. Gaps exceeding 7 separate the translates of the two sides for both outputs; moving these sides to distance 7 keeps their output sizes or reduces them. This produces an upper size of 43 for the input support, with $2^7$ subsets at most on each input. The explicit enumeration of all $7^{p-1}$ gap lists and all subsets $V$, and the separate elementary enumeration giving $h$, are provided in the companion C++ program. For the three minimizers (4) the compressed gap lists consist entirely of ones, so no larger original gap could have become one and uniqueness transfers to real inputs. [Exact checker](../../checks/planar-triangulation/six_triangle/ap_local.cpp)

## A recurrence with three exceptional terminal cases

Let $H(g)=\lfloor(g^2-14g+105)/28\rfloor$, and define the integer upper budget $E(0)=0$ and
\[
 E(g)=\max\bigl(\{E(g-1)\}\cup
 \{w+E(g-K(w)):w\ge1,\ w+K(w)\le g\}\bigr).
\]
The maximum over an empty family of nonempty profiles is supplied by the first term. Induction, using $g_{j+1}\ge w_j$ and (3), gives $\sum_{\ell\ge j}w_\ell\le E(g_j)$; the positive mass layers are an initial segment by compression. The term $E(g-1)$ allows unused budget.

For $g\ge14$,
\[
 E(g)=H(g)+e_{g\bmod14},\qquad
 (e_0,\ldots,e_{13})=(1,0,1,0,0,-1,-1,0,-1,-1,0,0,1,0).
 \tag{6}
\]
If $E(g)>H(g)$, the unique maximizing first mass is $w=3,4,5$ at $g=12,14,16$ respectively, and is $w=g-14$ at every other such budget. At the latter budgets $g-14$ is itself exceptional.

For clarity, all statements for $0\le g\le75$ are obtained by the stated recurrence and checked by the companion 23-line integer calculation. For $g\ge76$ prove (6) and uniqueness by induction. The candidate $w=g-14$ contributes $g-14+E(g-14)$, the claimed $H(g)+e_{g\bmod14}$ by $H(g)-H(g-14)=g-14$. All smaller $w\ge9$ at cost 14 give strictly less. For $1\le w\le8$ put $c=K(w)\in[7,13]$. The unfloored difference at separation $c$ is $c(2g-14-c)/28$, at least $7(152-14-13)/28>31$. The floor decreases this by less than one and the offset difference by at most two, so the value exceeds $w+E(g-c)$. For the unused-budget term the unfloored difference for $c=1$ is $(2g-15)/28>4$, which also yields strictness after the floor and the two offsets. This accounts for every candidate. [Integer recurrence checker](../../checks/planar-triangulation/six_triangle/ap_budget.py)

## Why no exceptional budget can violate the inequality

Suppose $N>H(g)$. Then $N=E(g)$, by (6) and its verified initial window. Every permitted first mass is a maximizing one, hence is unique. Write $w=w_0$ and $c=c_0$. In every exceptional case $w+K(w)=g$. The inequalities $c\ge K(w)$ and $g-c\ge w$ force equality in both, so $g_1=w$ and $c=K(w)$. The tail has its full optimal mass $E(g_1)$. At the three terminal budgets the tail budget is respectively $3,4,5$, too small to accommodate any nonempty input. Then (4) gives $\max V_0=\max P_0$.

Consider inductively an exceptional nonterminal profile. Its tail is another exceptional maximizing profile, since $g_1=g-14$ and $E(g)-w=E(g-14)>H(g-14)$. By induction its first height sets satisfy $\max V_1=\max P_1$. It remains to propagate this equality across the first layer. By (2) and $g_1=w_0$ we have $P_0=P'_1$, $V_0=V'_1$. Also $c_1=K(w_1)$ for the maximizing exceptional tail, terminal or otherwise, so equality holds in the first two set inclusions of (1) at $j=1$: their lower total cost is $c(P_1,V_1)\ge K(w_1)=c_1$. Therefore
\[
 P_0=P_1+T,\qquad V_0=(V_1+T)\cup(P_1+R).
\]
The common maximal height of $P_1,V_1$, shifted by 7, is then the maximal height of both $P_0,V_0$, since $\max R=3$ and $\max T=7$. This proves propagation for all exceptional profiles. The argument applies to any truncated sequence obeying (1), without asserting that the truncated sequence is itself a physical input.

In the actual configuration $P_0$ contains every occupied height of $A$. No interior point of a noncollinear planar hull can have its largest height. Thus $V_0$ cannot contain $\max P_0$. This contradicts the preceding conclusion and proves $N\le H(g)$. Finally $g\ge 7$ follows already from the first nonempty layer's charge and tail. We obtain
\[
 (g-7)^2\ge28(N-2)=28\tau(A),
\]
which is equivalent to the asserted triangulation inequality. This proof applies directly to arbitrary finite real $A$, including points in different cosets. The arithmetic enumerations are finite exact computer checks; no Lean formalization is asserted here.

[Independent proof audit and budget replay](../../checks/planar-triangulation/six_site_audit/progression-review.md)
