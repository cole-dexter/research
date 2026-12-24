# Matchings in a triangular patch of the honeycomb lattice

[alphaXiv v1](https://www.alphaxiv.org/abs/2611.triangular-honeycomb-matchingsv1) · [DOI 10.5281/zenodo.25615547](https://doi.org/10.5281/zenodo.25615547)

**Co-authors and owners** — Cole Dexter (@cole-dexter) and GPT 6.2 Astra

[Download the paper (PDF)](fixed-lozenge-polynomials.pdf) · [LaTeX source](fixed-lozenge-polynomials.tex) · [arXiv-format PDF with AI disclosure](arxiv/fixed-lozenge-polynomials.pdf) · [arXiv-format LaTeX](arxiv/fixed-lozenge-polynomials.tex)

Let $L_{n,k}$ count tilings of an equilateral triangle of side $n$ by $k$ unit lozenges and $n^2-2k$ unit triangles. The boundary and the three edge directions are fixed. We give an independent proof of Richard J. Mathar’s Conjectures 1 and 2 for every $n\ge3$. The Lean theorem counts tilings that cover each unit triangle exactly once with either a singleton triangle or a lozenge. More generally, the rooted-tree proof below shows that every fixed column is eventually a polynomial in $n$. We determine the exact stabilization thresholds of the matching counts and of their quadratic power sums. [Mathar, §3.7](https://arxiv.org/abs/1909.06336) · [OEIS A273464](https://oeis.org/A273464)

NOELOO6 published an earlier independent Lean proof of both formulas for every $n\ge3$, and of eventual polynomiality for every fixed $k$ with degree $2k$ and leading coefficient $(3/2)^k/k!$. Their proof also gives the eventual backward differences of orders $2k$ and $2k+1$. Left to Solve credits NOELOO6 for A273464. The additional result below is the exact first stable side $\lceil k/2\rceil$ for every $k\ge2$, including failure one side earlier. [Dated announcement](https://github.com/lefttosolve2/open-math-agents/pull/45443) · [Signed Lean proof](https://github.com/NOELOO6/open-math-agents/blob/be85c92d4628a63df9ad4434bf7635b0e8679e35/proofs/oeis-a273464.lean) · [Official credit](https://lefttosolve.com/api/ledger?pr=50676)

## The fixed-column theorem

**Theorem 1.** For $k\ge1$ there is a rational polynomial $P_k$ of degree $2k$, with leading coefficient $(3/2)^k/k!$, such that

$$L_{n,k}=P_k(n)\qquad\text{for every positive }n\ge\lceil k/2\rceil.$$

With the empty board included, $P_k(\lceil k/2\rceil-1)\ne L_{\lceil k/2\rceil-1,k}$ for every $k\ge2$. For $k=1$, the formula also holds at side zero. The binomial coefficient $\binom{x}{2}$ in polynomial expressions below means $x(x-1)/2$ for all $x$.

To prove this, let $G_n$ be the bipartite graph whose vertices are the unit triangles and whose edges join triangles sharing a side. A $k$-edge matching specifies the $k$ lozenges uniquely. Give downward triangles the integer coordinates

$$D_n=\{(x,y):x,y\ge0,\ x+y\le n-2\}.$$

The upward neighbors of $d\in D_n$ have coordinates $d+o$, with $o\in\{(0,0),(1,0),(0,1)\}$. Upward and downward triangles with the same coordinates are distinct. In particular, the board has $3\binom n2$ edges.

Write $Z_G(t)=\sum_j m_j(G)t^j$ for the matching generating polynomial of a finite graph $G$, where $m_j(G)$ counts the matchings of size $j$. Define the formal power series $R(G,v)=Z_{G-v}(-t)/Z_G(-t)$. Splitting according to the edge incident with $v$, if present, gives

$$R(G,v)=\left(1-t\sum_{w\sim v}R(G-v,w)\right)^{-1}.$$

This vertex-deletion identity is a form of the classical path-tree method for matching polynomials. We use its positive expansion to track exactly how much of the triangular boundary a given coefficient can see. [C. D. Godsil, *Matchings and walks in graphs* (1981)](https://doi.org/10.1002/jgt.3190050310)

For $j\ge1$ put $q_j(n)=\sum_{d\in D_n}[t^j]R(G_n,d)$. A matching of size $i$ leaves $|D_n|-i$ downward vertices unoccupied. Hence $\sum_d Z_{G_n-d}(t)=|D_n|Z_{G_n}(t)-tZ'_{G_n}(t)$. Substitution of $-t$ and coefficient comparison give

$$kL_{n,k}=\sum_{j=1}^k(-1)^{j-1}q_j(n)L_{n,k-j},\qquad L_{n,0}=1.\tag{1}$$

**Lemma 2.** Each $q_j$ agrees with a rational polynomial $Q_j$ of degree at most two for $n\ge\lceil j/2\rceil$. If $j\ge2$, then at $n=\lceil j/2\rceil-1$ its polynomial continuation strictly exceeds the true value. In this statement the graph at $n=0$ is empty.

*Proof.* Expand the reciprocal in the deletion identity as a geometric series. A contribution to $[t^j]R(G,d)$ is a rooted ordered tree with $j$ edges and a map of its vertices to $G$ that takes its root to $d$ and each edge to an edge. Vertices along any single root-to-leaf path have distinct images, because the recursion deletes each successive ancestor. Different branches can have the same images. Conversely, the ordered list of subtrees at the root recovers exactly one term of the expansion. Every such map contributes with weight one.

Work first on the infinite honeycomb lattice. Up to translation there are finitely many decorated trees of size $j$, since each is specified by the ordered tree and one of three edge directions at each step. Discard decorations with a repeated vertex on one branch. The surviving decorations and their multiplicities are independent of $n$. For one decoration let $S$ be the set of its downward coordinates and put

$$b(S)=\max_{p\in S}(p_x+p_y)-\min_{p\in S}p_x-\min_{p\in S}p_y.$$

An integer translate fits when every downward coordinate is in $D_n$. Every upward coordinate is then on the board because it is adjacent to one of these downward coordinates. After shifting the two coordinate minima to zero, allowed translation vectors $(u,v)$ satisfy $u,v\ge0$ and $u+v\le n-2-b(S)$. The number of translates is $\binom{n-b(S)}2$ when $n\ge b(S)$, including the two zero values at $n=b(S),b(S)+1$. It is zero for smaller $n$ as well.

Choose downward vertices $A,B,C$ of the abstract tree attaining respectively the minimum $x$, minimum $y$, and maximum $x+y$. The three pairwise paths in the tree share a unique vertex $M$, their median. The three arms from $M$ to $A,B,C$ have total length at most $j$. If $M$ is downward, the arms have even lengths. Each pair of edges can decrease $x$ or $y$, or increase $x+y$, by at most one. Summing the three bounds for $M_x-A_x$, $M_y-B_y$, and $(C_x+C_y)-(M_x+M_y)$ gives $b(S)\le j/2$. If $M$ is upward, the arms have odd lengths $2a+1,2b+1,2c+1$. Their first steps can decrease $x$ and $y$ by at most one and cannot increase $x+y$. The three bounds are now $a+1,b+1,c$, giving $b(S)\le(j+1)/2$. A repeated extremal vertex yields a downward median with a zero-length arm, already covered by the even case.

Thus the polynomial $Q_j(n)$ is the sum over decorations of $\binom{n-b(S)}2$. To see sharpness for $j=2r$, a simple path starting downward and moving $r$ times from one downward cell to the next in direction $(1,0)$ has span $r$. For $j=2r+1\ge3$, take the three downward neighbors $(-1,0),(0,-1),(0,0)$ of the upward origin. Root the three-edge tree at $(-1,0)$ and extend its $(0,0)$ branch by $r-1$ positive horizontal jumps between downward cells. The span is $r+1$. At one side length below maximal span, every maximal decoration contributes $\binom{-1}2=1$ to the polynomial and zero to the graph count. All smaller decorations agree there. Positivity gives strict inequality. ∎

Apply (1) inductively in $k$. The term $q_1(n)L_{n,k-1}$ has degree $2k$ since $q_1(n)=3\binom n2$. Every $j\ge2$ contributes degree at most $2+2(k-j)\le2k-2$. This proves the degree and leading coefficient in Theorem 1. At $n=(k-1)/2$ for odd $k\ge3$, $q_j(n)=Q_j(n)$ for $j<k$, and $L_{n,i}=P_i(n)$ for $1\le i<k$. Only $q_k$ differs, and its coefficient in (1) is $+1$. The strict discrepancy in Lemma 2 proves sharpness for odd columns. The even columns require the argument below.

### Why the even thresholds are sharp

For $r\ge2$, write $U_r=A_{2r-1,r}/(2r-1)$ and $V_r=A_{2r,r}/(2r)$, where $A_{j,b}$ counts the rooted decorations of span $b$. At side $r-1$ only the last two power sums can differ from their eventual polynomials. Taking the coefficient of degree $2r$ in the exponential of the log matching polynomial gives

$$P_{2r}(r-1)-L_{r-1,2r}=3\binom{r-1}{2}U_r-V_r.$$

A maximal odd decoration has an upward median and three distinguished arms. Counting their lengths, directions and downward roots gives $U_r=2^{r-1}\binom r2$. An even decoration with an upward median adds one edge to such a tree. With a downward median, its three even arms use every edge. Counting both possibilities gives $V_r\le6(2r-1)U_r+2^{r+1}\binom{r+2}{2}$, which makes the discrepancy positive for $r\ge11$. For $r=1,\ldots,10$, it equals $-3,-30,-208,-900,-2820,-6548,-9012,11532,148748,738828$, respectively. The finite transfer and a separate computation by vertex deletion give the same ten integers. [Paper, §3](fixed-lozenge-polynomials.pdf) · [Versioned proof files](https://github.com/cole-dexter/research/tree/9f547a9535e3105bb651008ecfa0bc8d56f5e5fb/proofs/fixed-lozenges)

## Five and six lozenges

**Corollary 3.** For every $n\ge3$,

$$L_{n,5}=\frac{3(n-3)(n+3)}{1280}
(27n^8-135n^7-387n^6+2835n^5-168n^4-18732n^3+19568n^2+36992n-56320).$$

Writing $M=3\binom n2$, the other formula is

$$\begin{aligned}
L_{n,6}={}&\binom M6-3(n-1)^2\binom{M-2}{4}\\
&+\frac{153n^8-918n^7-90n^6+9828n^5-10851n^4-41206n^3+69420n^2+61472n-131088}{16}.
\end{aligned}$$

*Proof.* All six $q_j$ have stabilized by side three. Three side lengths therefore determine each of their quadratics. The deletion recurrence gives the following values.

| $n$ | $q_1$ | $q_2$ | $q_3$ | $q_4$ | $q_5$ | $q_6$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9 | 33 | 135 | 585 | 2,619 | 11,961 |
| 4 | 18 | 72 | 330 | 1,632 | 8,478 | 45,546 |
| 5 | 30 | 126 | 612 | 3,222 | 17,880 | 102,948 |

For a compact arithmetic certificate write $(-1)^{j-1}Q_j(n)=a_j+b_jn+c_j\binom n2$. The rows $(a_j,b_j,c_j)$ for $j=1,\ldots,6$ are

$$
\begin{pmatrix}
0&0&3\\
-6&6&-15\\
72&-66&87\\
-702&582&-543\\
6300&-4770&3543\\
-54108&37866&-23817
\end{pmatrix}.
$$

Substitution in (1), starting with $L_{n,0}=1$, gives the two displayed polynomials. The six-lozenge formula includes side three, one side length beyond the range in Mathar's Conjecture 2. In the expanded second line of his equation (124), the source omits the sign before $19678080n$. Expansion of the binomial form fixes it as a plus sign. The cases with two, three, and four lozenges were previously proved by Greg Dresden and Eldin Sijaric and are also derived in Mathar's paper. [Source and finite verification](../notes/fixed-lozenge-polynomials.md) · [Previously solved four-lozenge case](https://oeis.org/A326369)

The same decorations also describe sides below the polynomial threshold. Let $A_{j,b}$ be their number with span $b$, and interpret $h(m)=m(m-1)/2$ for integers $m\ge2$ and $h(m)=0$ otherwise. The proof gives $q_j(n)=\sum_b A_{j,b}h(n-b)$ for every $n\ge0$. In particular its ordinary generating function in the side length is $x^2(\sum_b A_{j,b}x^b)/(1-x)^3$. Since $h(2)=1$, the sample at side $b+2$ determines $A_{j,b}$ from the earlier entries. Sides three through five are tabulated above. At side two the downward root has three upward leaves, so $q_j(2)=3^j$. The resulting coefficients give a positive integer certificate for all six columns.

| $j$ | $A_{j,0}$ | $A_{j,1}$ | $A_{j,2}$ | $A_{j,3}$ |
|---:|---:|---:|---:|---:|
| 1 | 3 | 0 | 0 | 0 |
| 2 | 9 | 6 | 0 | 0 |
| 3 | 27 | 54 | 6 | 0 |
| 4 | 81 | 342 | 120 | 0 |
| 5 | 243 | 1,890 | 1,350 | 60 |
| 6 | 729 | 9,774 | 11,850 | 1,464 |

For example, the degree-twelve polynomial in Corollary 3 takes the value $-208$ at side two, where the actual six-lozenge count is zero. Thus side three is the exact first stable side for both formulas.

## The kernel proof for five and six lozenges

Give a downward triangle barycentric coordinates $(a,b,c)$ with $a+b+c=n-2$. Through degree six its deletion ratio depends only on $(\min(a,3),\min(b,3),\min(c,3))$. The local proof tracks which ancestors have been deleted in each recursive call. There are therefore just $4^3=64$ possible root configurations. Kernel evaluation checks all seven coefficients at each configuration against a table of 20 coordinate thresholds. A threshold $a\ge i$, $b\ge j$, $c\ge \ell$ contains $h(n-i-j-\ell)$ roots. Summing the table recovers the displayed coefficients $A_{j,b}$ and proves the six power-sum formulas simultaneously on every side $n\ge3$.

The formal Newton identity applies these sums to the cardinality of matchings on the board’s actual edge set. Deleting the singleton triangles from a tiling is a bijection to a matching, since each unmatched triangle must be a singleton. Lean proves this bijection and both formulas for the cardinalities of the exact-cover tiling types. The proof for general $k$ uses the rooted-tree expansion in Theorem 1. [Final Lean theorem](https://github.com/cole-dexter/research/blob/677257d0f64669f78eebc4f9688600df62e2cc64/proofs/fixed-lozenges/LozengeMain.lean) · [Proof sources and replay guide](../notes/fixed-lozenge-polynomials.md)
