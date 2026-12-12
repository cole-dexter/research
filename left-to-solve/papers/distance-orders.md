# The growth constant for orders of distances and midpoints on a line

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note.

For $x_1<\cdots<x_n$ on the line, let $S_n$ count the strict orders of the distances $x_j-x_i$ for $i<j$, and let $r_0(n)$ count the strict orders of the midpoints $(x_i+x_j)/2$ for $i<j$. In each count we require the quantities being ranked to be pairwise distinct. The two counts differ even for three points, when $S_3=2$ and $r_0(3)=1$.

In [*Application of arrangement theory to unfolding models*, p. 8](https://arxiv.org/pdf/1004.0043v2#page=8), Hidehiko Kamiya, Akimichi Takemura and Norihide Tokushige ask

> It would be interesting to prove (or disprove) the existence of $\lim\{r_0(m)\}^{1/m}/m^2$.

The limit exists. It is the same as the corresponding limit for the number of combinatorial types of Golomb rulers, [OEIS A237749](https://oeis.org/A237749). Let $z$ be the unique positive solution of
$$
(4-z)(e^z-1)=4z,
\qquad
U=\frac{2e^{-3z/4}}{4-z}.
$$
Then
$$
\boxed{\displaystyle
\lim_{n\to\infty}\frac{r_0(n)^{1/n}}{n^2}
=\lim_{n\to\infty}\frac{S_n^{1/n}}{n^2}
=eU\approx 0.90322282.}
$$

## A common arrangement theorem

In $\mathbb R^n$ let $\mathcal A_n$ consist of all hyperplanes of the following three forms, without duplicates and with different indices denoting distinct labels within each equation.
$$
x_i=x_j,\qquad x_i+x_j=2x_k,\qquad x_i+x_j=x_k+x_\ell.
$$
Let $\mathcal Q_n$ consist of the four-distinct-label hyperplanes alone. For any arrangement $\mathcal B$ write $C(\mathcal B)$ for its number of chambers, the connected components of the complement. Write $C_n=C(\mathcal A_n)$.

**Theorem.** For any choice of $\mathcal Q_n\subseteq\mathcal B_n\subseteq\mathcal A_n$ for every $n$,
$$
\lim_{n\to\infty}\frac{C(\mathcal B_n)^{1/n}}{n^3}=U\approx0.33227711.
$$
It suffices to obtain the lower bound for $\mathcal Q_n$ and the upper bound for $\mathcal A_n$, since adding walls cannot decrease the chamber count.

## From chambers to orders

The mid-hyperplane arrangement $\mathcal M_n$ consists of $\mathcal Q_n$ and the coordinate equalities. Two midpoints of distinct pairs are equal precisely on one of these walls, according as their pairs are disjoint or share an index. On the sector $x_1<\cdots<x_n$ each realizable strict order is an intersection of open linear half-spaces and hence a single chamber. All $n!$ sectors contribute equally by symmetry. This gives $C(\mathcal M_n)=n!r_0(n)$, as in [Kamiya, Takemura and Tokushige, p. 5, equation (2)](https://arxiv.org/pdf/1004.0043v2#page=5).

For distances the extra walls $2x_k=x_i+x_j$ represent equal distances from $x_k$ to two other points. More generally $|x_i-x_j|=|x_k-x_\ell|$ is equivalent to one of two signed linear equalities. For disjoint pairs both are four-label walls. For pairs sharing a label they give a coordinate coincidence or a midpoint equation. On each ordered sector all distances are linear, so the same convexity argument gives $C_n=n!S_n$. Equivalently, $S_n$ counts strict orders of all sums $x_i+x_j$ with $i\le j$, since their equality walls are precisely $\mathcal A_n$. Exponentiating the coordinates and reversing the indexing gives the product formulation of A237749. These two factorial identities explain the factor $e$ in the answer, since $(n!)^{1/n}/n\to 1/e$.

[Arseniy Akopyan's MathOverflow question](https://mathoverflow.net/questions/352785) asks how many permutations arise from ranking pairwise distances. If labels may occur in any coordinate order, write $L_n$ for the resulting count. The largest distance identifies the two extreme labels. Choosing one of them as the left endpoint determines the coordinate order by increasing distance from that endpoint. Both choices occur by reflection. Thus for $n\ge2$ each ranking occurs in exactly two chambers, giving $L_n=C_n/2$ and
$$
\lim_{n\to\infty}\frac{L_n^{1/n}}{n^3}=U.
$$

For exact finite counts let $r(F)$ be the rank over $\mathbb Q$ of the normals of the walls in $F$. The Whitney expansion and Zaslavsky's region formula give
$$
2L_n=n!S_n=C_n=\sum_{F\subseteq\mathcal A_n}(-1)^{|F|-r(F)}.
$$
The same sum over $\mathcal M_n$ gives $n!r_0(n)$. Every intersection is nonempty because the walls are central, and their integer normals have the same rank over $\mathbb Q$ and $\mathbb R$.

### Prior exact counts

[Beck, Bogart and Pham, *Enumeration of Golomb Rulers and Acyclic Orientations of Mixed Graphs*, Theorem 1](https://arxiv.org/abs/1110.6154) give $S_n=(-1)^{n-2}g_{n-1}(0)$ in terms of the Golomb counting quasipolynomial. [España, Leoncini and Ugalde, *Combinatorics of the paths towards synchronization*, pp. 10–12](https://arxiv.org/pdf/2205.05948v1#page=10) identify the distance orders with combinatorial types of Golomb rulers and give values through $n=9$ in Table 2. The integer restriction on marks does not change the count, since each nonempty open chamber contains a rational point which can be translated and scaled to an integer ruler.

[Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*, pp. 5–6](https://arxiv.org/pdf/2611.22656v3#page=5) explicitly identifies $C_n=n!\,\mathrm{A237749}(n)$ by the arrangement method and computes its characteristic polynomial through seven marks after quotienting out translations. Common translation preserves every defining equation and leaves the chamber count unchanged. For example, $C_4=240$, $S_4=10$ and $L_4=120$, while $r_0(4)=2$.

## Two facts about arrangements

We will bound the number of chambers from above by the number of independent sets of normals, and from below by the number of distinct flats. A flat is any intersection of walls including the whole space, given by the empty intersection. Add a new wall $G$ to a real central arrangement. Restrict the old arrangement to $G$, retaining distinct intersections with $G$. Each chamber of the restriction is the intersection of $G$ with exactly one old chamber. That old chamber splits in two by convexity and openness. Thus the number of chambers increases by the chamber count of the restriction. Every new flat is a flat in the restriction, so induction from the empty arrangement proves the lower bound. The upper bound follows by lifting independent sets, as detailed below. See also [Stanley, *An Introduction to Hyperplane Arrangements*](https://math.mit.edu/~rstan/arrangements/arr.pdf) for the standard arrangement formulas.

The number of walls in the full arrangement is
$$
H_n=\binom n2+3\binom n3+3\binom n4=\frac{n^4}{8}+O(n^3).
$$

## Upper bound by deleting labels of degree one

Let $z$ be the unique positive solution of
$$
(4-z)(e^z-1)=4z.
$$
We prove
$$
\limsup_{n\to\infty}\frac{C_n^{1/n}}{n^3}
\le U=\frac{2e^{-3z/4}}{4-z},
\qquad 0.332277106<U<0.332277107.
$$

### Reducing the chamber count to a count of bases

The number of chambers of a real central arrangement is at most the number of linearly independent subsets of its normals, choosing one normal per hyperplane. Indeed, add one wall at a time and apply the deletion and restriction recurrence above. Independent sets in the arrangement restricted to the new wall lift to independent sets containing the new normal. Choose a fixed representative for each restricted wall and use the fact that the restricted normals are orthogonal projections. This lift is injective, and the old independent sets do not contain the new normal. Induction proves the bound.

Our normals have rank $n-1$, since the entries in each sum to zero and the coordinate differences span that subspace. Write $B_n$ for the number of bases, meaning independent sets of $n-1$ walls. Set $h_n=\lfloor n/\sqrt{\log n}\rfloor$. Independent sets of size below $n-h_n$ number at most $n\binom{H_n}{n-h_n}$ for large $n$, where $H_n=n^4/8+O(n^3)$ by counting the three types of walls. After taking the $n$th root and dividing by $n^3$ this bound tends to zero. Indeed, by $\binom{H_n}{j}\le(eH_n/j)^j$, the logarithm is at most $3n\log n-3h_n\log n+O(n)$.

All larger independent sets extend to bases. Each basis has at most $\sum_{i\le h_n}\binom{n-1}{i}=\exp(o(n))$ subsets of these sizes. Thus it suffices to bound $B_n$ at the claimed scale.

### The cost of a basis with no degree-one label

On $m$ labels, define a label's degree as the number of chosen walls in which its coefficient is nonzero. Every label has positive degree in a basis, since the rows without any one label span a space of dimension at most $m-2$. Denote by $D_m$ the number of bases in which every label has degree at least two. We claim that
$$
D_m\le m^{3m}\,A^m\exp(o(m)),\qquad
A=\frac{32}{e^3}\frac{e^z-1-z}{z^4}.
$$

There are $J_m=\binom m2+3\binom m3=O(m^3)$ walls using fewer than four labels. The number of bases containing at least $h_m$ such walls is bounded above by
$$
\binom{J_m}{h_m}\binom{H_m}{m-1-h_m}.
$$
Its logarithm is at most $3m\log m-h_m\log m+O(m)$ by the same binomial estimate, since $h_m\log(m/h_m)=o(m)$. This contribution is negligible.

Encode an ordered basis as a word of length $N=4(m-1)$ by writing each equation $x_i+x_j=x_k+x_\ell$ as four successive labels. For $x_i+x_j=2x_k$ repeat $k$, and for $x_i=x_j$ write $x_i+x_i=x_j+x_j$. Each word determines its unordered basis. Each four-distinct-label equation has eight encodings by interchanging the sides and the summands on either side. Thus every remaining basis has at least $(m-1)!\,8^{m-1-h_m}$ encodings.

In a basis counted by $D_m$, every label appears at least twice in the word. The number of words with this property is
$$
N! [v^N](e^v-1-v)^m
\le N!\frac{(e^z-1-z)^m}{z^N}.
$$
Indeed a label of multiplicity $s\ge2$ contributes $v^s/s!$, and the inequality uses nonnegative coefficients. Dividing by the encoding multiplicity and applying Stirling's formula proves the claim. The factorial ratio contributes $m^{3m}(4^4e^{-3})^m\exp(o(m))$ before dividing by the powers of eight.

The estimate holds with any positive evaluation point in place of $z$. To minimize $(e^v-1-v)/v^4$, consider
$$
\phi(v)=\frac{v(e^v-1)}{e^v-1-v}.
$$
This is the mean of the distribution on integers $s\ge2$ with probabilities proportional to $v^s/s!$. Differentiating the series shows that $v\phi'(v)$ is its variance, strictly positive. The mean increases from $2$ to infinity, so $\phi(v)=4$ has just one solution, the stated $z$. This is the minimum since the logarithmic derivative of the objective is $(\phi(v)-4)/v$. At this point
$$
e^z-1-z=\frac{z^2}{4-z},\qquad
A=\frac{32e^{-3}}{z^2(4-z)}.
$$

For arbitrary bases, the simpler bound $B_m\le\binom{H_m}{m-1}$ gives
$$
B_m\le m^{3m}(e/8)^m\exp(o(m)).
$$

### Deleting and recording labels

Start from a basis on $n$ labels. While more than $\lfloor n/2\rfloor$ labels remain and some label has degree one, delete the least such label and its unique incident row. The remaining rows are independent on the remaining coordinates, since each has zero in the deleted coordinate. There are exactly one fewer rows than labels, so the remaining set is again a basis. Stop with $m$ labels.

We can record the surviving label set, its basis, and for each deleted label the single row deleted with it. These data determine the original basis by union. There is no need to record a deletion order. The number of original walls involving any specified label is
$$
H_n-H_{n-1}=\frac{(n-1)^3+n-1}{2}\le\frac{n^3}{2}.
$$
Consequently
$$
B_n\le\sum_{m=\lfloor n/2\rfloor}^{n}
\binom nm\left(\frac{n^3}{2}\right)^{n-m}
\begin{cases}
 B_m,&m=\lfloor n/2\rfloor,\\
 D_m,&m>\lfloor n/2\rfloor.
\end{cases}
$$

Write $c=m/n$. For $m>\lfloor n/2\rfloor$, the $n$th root of the corresponding summand divided by $n^3$ is at most
$$
F(c)\exp(o(1)),\qquad
F(c)=\frac{(A c^2)^c}{(2(1-c))^{1-c}}.
$$
This follows from $\binom nm\le c^{-cn}(1-c)^{-(1-c)n}$, with continuous endpoint values. The errors are uniform since $m\ge\lfloor n/2\rfloor$. For the one term with $m=\lfloor n/2\rfloor$, replace $A$ by $e/8$ and take $c\to1/2$, obtaining an upper bound of $\sqrt{e/32}+o(1)$. There are only $O(n)$ summands, so maximizing these bounds suffices.

### Exact maximization

For $1/2<c<1$,
$$
\frac{d}{dc}\log F(c)=\log\big(2Ae^3c^2(1-c)\big).
$$
The critical equation is
$$
c^2(1-c)=\frac{1}{2Ae^3}=\frac{z^2(4-z)}{64}.
$$
The solution $c_*=z/4$ lies in $(2/3,1)$, and the right side is less than $1/8$, since $3.59<z<3.60$. On $[1/2,1]$ the function $c^2(1-c)$ increases from $1/8$ to its peak at $2/3$, then decreases to zero. Hence $F$ increases to $c_*$ and then decreases. Substitution gives
$$
F(c_*)=\frac{e^{-3c_*}}{2(1-c_*)}=\frac{2e^{-3z/4}}{4-z}=U.
$$

For a rational verification of the numerical comparisons, put $l=3.59351196944$, $r=3.59351196945$ and
$$
P(x)=\sum_{i=0}^{30}\frac{x^i}{i!},\qquad
Q(x)=P(x)+\frac{x^{31}}{31!}\frac1{1-x/32}.
$$
For $0<x\le4$ the Taylor tail gives $P(x)<e^x<Q(x)$. Direct rational substitution gives $(4-l)(P(l)-1)>4l$ and $(4-r)(Q(r)-1)<4r$, so $l<z<r$. The function $2e^{-3x/4}/(4-x)$ is increasing on this interval, and
$$
0.332277106<\frac{2}{(4-l)Q(3l/4)}
<U<\frac{2}{(4-r)P(3r/4)}<0.332277107.
$$
In particular $\sqrt{e/32}<0.30<U$, using $e<Q(1)<2.8$. This also checks the term where deletion stops at the size cutoff and completes the proof.

## Matching lower bound by constructing flats

We construct many different intersections using just four-label walls. The technical issue is that several sets of walls can define the same intersection. We use rank over the field of two elements to detect and remove a small number of problematic rows so the surviving intersections identify the surviving walls uniquely.

Fix $c=c_*=z/4$ and take $m$ to be a nearest integer to $cn$. First choose a set of $m$ **core labels** among the $n$ labels. Every core label will occur at least twice among the rows supported on the core. Every other label will have its own row that we can eliminate. All row vectors have two coefficients $1$, two coefficients $-1$, and all other coefficients zero. We identify opposite choices of the overall sign. Reducing modulo two gives the incidence vector of the four labels.

### Counting and sampling the core

Fix $m$ labels with $m/n\to c>0$ and put $t=m-\lceil\sqrt m\rceil$. Let $\mathscr D$ consist of the $t\times m$ zero-one matrices with exactly four ones in each row and at least two ones in each column. Take $M$ uniformly from $\mathscr D$, and place the four labels of each row in an independently uniform order in four slots.

We use two results from [Pittel and Sorkin, *The satisfiability threshold for k-XORSAT*](https://arxiv.org/abs/1212.3822v2), with $k=4$. Theorem 2 gives that $Mx=b$ over $\mathbb F_2$ is solvable with probability $1-o(1)$ for an independent uniform right hand side $b$. Indeed $t/m\to1>2/4$ and $m-t\to\infty$. If the row rank were less than $t$, at most half the right hand sides would be solvable. Consequently
$$
\Pr(\operatorname{rank}_{\mathbb F_2}M=t)=1-o(1).
$$

Let $f(u)=e^u-1-u$ and take $\lambda>0$ such that $\lambda f'(\lambda)/f(\lambda)=4t/m$. This ratio increases strictly from $2$ to infinity as $\lambda$ increases, since its derivative times $\lambda$ is the variance of the distribution assigning probability $\lambda^j/(j!f(\lambda))$ to $j\ge2$. Thus $\lambda\to z$, where $zf'(z)/f(z)=4$. Lemma 7, equations (6)–(8), applies for any limiting ratio in $(2/4,\infty)$. It gives
$$
|\mathscr D|=\Theta\left(
\frac{(4t)!}{(4!)^t\sqrt m}\frac{f(\lambda)^m}{\lambda^{4t}}
\right).
$$
Equivalently, the ordered slots form a uniform word of length $4t$ in which every label occurs at least twice, conditioned on the four slots of each row being distinct. This conditioning has probability bounded away from zero by (7). Including three choices of wall for each support and dividing by the possible permutations of the rows gives the scale
$$
\frac{3^t}{t!}|\mathscr D|
=(A m^3)^m\exp(o(m)),\qquad A=\frac{32}{e^3}\frac{f(z)}{z^4},
$$
by Stirling's formula and $(m-t)\log m=o(m)$.

We will also use the following local bound. For any $1\le j\le m/2$, prescribing the values of any $j$ slots has probability at most $(K/n)^j$, with $K$ independent of $n,j$ and the prescription. In fact, if the prescription uses $a\le j$ different labels, dropping the residual multiplicity requirements on those labels gives at most
$$
(4t-j)!\,[u^{4t-j}]e^{au}f(u)^{m-a}
$$
completions before conditioning. The coefficient is at most
$$
O(m^{-1/2})\,\lambda^{-(4t-j)} e^{a\lambda} f(\lambda)^{m-a}.
$$
To see the factor $O(m^{-1/2})$, divide the coefficient by the other factors in this last display. The quotient is a point probability for the sum of $m-a$ independent variables of the distribution above and an independent Poisson variable of mean $a\lambda$. For the first distribution, with characteristic function $\phi$ and masses $p_i$, one has
$$
|\phi(\theta)|^2\le 1-2p_2p_3(1-\cos\theta)\le e^{-\delta\theta^2}
\qquad (|\theta|\le\pi)
$$
for some fixed $\delta>0$, since $\lambda\to z>0$. Fourier inversion bounds every point probability by the integral of $e^{-\delta(m-a)\theta^2/2}$ against $d\theta/(2\pi)$, which is $O(m^{-1/2})$. Dividing the completion bound by the total number $(4!)^t|\mathscr D|$ of conditioned words proves the claim, since $(4t-j)!/(4t)!\le (4t-j)^{-j}$ and $m$ is proportional to $n$.

### Adding the remaining labels

Independently for each of the $n-m$ outside labels $i$, choose a uniformly random three-element subset of the other $n-1$ labels. Call them its parents. Select one of the three walls supported on the resulting four labels. We think of $i$ as the pivot and draw directed edges from $i$ to each outside parent.

With probability bounded below by a positive constant, the directed graph has no cycle. Indeed the expected number of directed cycles of length $j\ge2$ is at most
$$
\frac1j\left(\frac{3(n-m)}{n-1}\right)^j.
$$
The ratio tends to $3(1-c_*)<1/3$, so the sum is less than $1/2$ for large $n$. In an acyclic system, ordering the outside labels with all parents first makes the outside block triangular with ones on the diagonal modulo two. With probability bounded away from zero the whole matrix of $t+n-m$ rows therefore has full row rank modulo two, and the attachment graph is acyclic.

Moreover the unordered set of walls then determines the core and all the attachments. No core label can be the first one deleted from the core by repeatedly removing degree-one labels and their rows. While any outside labels remain, one of them has no incoming edges, hence occurs just in its own row. Conversely any outside label of degree one is of this kind. Deleting it preserves the construction. Thus only the original core remains at termination, and every outside pivot is recovered. Full row rank ensures no support is duplicated. Permuting core rows accounts for the $t!$ factor already included in the count.

### Excluding short sums of rows

We call a set of at least two rows bad if its sum over $\mathbb F_2$ has Hamming weight at most four. This means at most four labels occur an odd number of times. We show that $O(\log n)$ row deletions remove all bad sets in a positive proportion of the systems.

Give each outside row a prescribed first slot for its pivot and order its three parents uniformly. Each specified triple has probability at most $(K/n)^3$, allowing an increase in the constant of the core slot estimate. The following estimates use the sampling before imposing acyclicity and rank. Thus the independence of the outside triples and the core slot estimate both apply.

First consider sets up to $\delta n$ rows for a sufficiently small fixed $\delta>0$. In detail, for $r$ rows with $p$ prescribed pivots there are at most
$$
\binom{4r}4 (4r)^{2r-2} n^{2r+2-p}
$$
assignments of all slots giving a sum of weight at most four over $\mathbb F_2$. One may leave four slots unpaired and pair all others by equal values, and the distinct pivots fix $p$ of the resulting $2r+2$ values. No pair can contain two distinct pivots. If fewer than four values have odd multiplicity, simply break enough pairs to get four unpaired slots. Each assignment has probability at most $(K/n)^{4r-p}$, increasing $K$ to allow for the uniform ordered triples outside the core. Take $\delta$ small enough that $4\delta n\le m/2$. Summing over row sets gives the expectation bound
$$
\binom nr \binom{4r}4 (4r)^{2r-2} n^{2r+2-p}(K/n)^{4r-p}
\le C n^2 r^2 (K' r/n)^r
$$
uniformly in $p$, using the maximum over $p$ for each $r$. Consecutive terms on the right have ratio at most $C' r/n$ for $r\ge2$, so by decreasing $\delta$ the sum from $2$ to $\lfloor\delta n\rfloor$ is bounded by twice its first term, hence $O(1)$. With probability $1-o(1)$ there are at most $\lceil\log n\rceil$ such subsets.

On the full rank event distinct row subsets have distinct sums, so there are at most $\sum_{j=0}^4\binom nj$ subsets in total giving weight at most four. A uniform sample of $\lceil 6\delta^{-1}\log n\rceil$ rows without replacement misses any one of size above $\delta n$ with probability at most $(1-\delta)^{6\delta^{-1}\log n}\le n^{-6}$. A union bound proves that a sample hitting all such subsets exists. Delete this sample and one row from each of the remaining bad subsets of size at most $\delta n$. Deletion creates no new bad subsets, so $O(\log n)$ deletions suffice.

### Why the remaining walls are identifiable

Let $W$ be the real span of the surviving rows. Every integer vector $v\in W$ reduces modulo two to a sum of those rows. Indeed they still have full row rank modulo two, hence a square full-rank minor with odd determinant. Solving on its columns gives rational coefficients with odd denominators, so we may reduce the linear combination modulo two.

Suppose a wall of $\mathcal Q_n$ contains the intersection of the surviving walls. Its normal $v$ belongs to $W$. Its reduction has weight four, so the absence of bad sets forces this reduction to equal one surviving row modulo two. Let that row be $w$. Thus $v,w$ have the same four-label support. If they are different partitions of this support, then $(v-w)/2$ is an integer vector in $W$ reducing to weight two. No such weight occurs, since a single row has weight four, two or more rows give weight greater than four, and the empty sum gives zero. Therefore the wall is one of the surviving walls.

It follows that the flat determines precisely the surviving wall set. To recover the original wall set we need only record the $O(\log n)$ deleted walls. There are $O(n^4)$ possible walls, giving at most $\exp(O((\log n)^2))$ records per flat, even if the choice of deletions is nonunique. Recall that we recover the core and outside pivots **after** restoring the deleted rows.

### The resulting count

The successful systems form a proportion bounded away from zero. Indeed the acyclic event has a fixed positive lower bound, and failure of full core rank or of the small-set estimate has probability tending to zero. Dividing by $t!$ for core row order and using the flat bound gives
$$
C(\mathcal Q_n)\ge \binom nm \frac{3^t |\mathscr D|}{t!}
\left(3\binom{n-1}3\right)^{n-m}
\exp\big(-O((\log n)^2)\big).
$$
Using the core estimate, Stirling's formula and $m/n\to c_*$, the $n$th root of the right side divided by $n^3$ tends to $F(c_*)=U$. This proves the common arrangement theorem.

## Error bounds

The same construction and enumeration give
$$
(Un^3)^n\exp\big(-O((\log n)^2)\big)
\ \le\ C_n\ \le\ O\big((Un^3)^n n^{-13/2}\big).
$$

### Lower estimate

Keep $m$ within $1$ of $c_*n$, set $t=m-\lceil\log m\rceil$ and retain all the sampling rules above. Both Pittel–Sorkin results still apply, as $m-t\to\infty$. The local slot bound holds with the same proof. Now $\lambda=z+O((\log m)/m)$ by strict positivity of the derivative at $z$. Hence
$$
\frac{3^t}{t!}|\mathscr D|
=(A m^3)^m\exp\big(O((\log m)^2)\big).
$$
Indeed replacing $t$ by $m$ changes the log factorials by $O((\log m)^2)$, and the changes in the other logarithms are $O(\log m)$. The number of choices of the core label set is $\binom nm=\exp(n[-c_*\log c_*-(1-c_*)\log(1-c_*)]+O(\log n))$. For the other labels, $3\binom{n-1}3=(n^3/2)(1+O(1/n))$ choices per row give only a bounded factor of loss compared with $(n^3/2)^{n-m}$, and the acyclic event still has probability bounded below by a positive constant.

The same short-set count and hitting argument remove all bad sets with $O(\log n)$ deletions. The recording cost is therefore $\exp(O((\log n)^2))$, which proves the refined lower bound for $C(\mathcal Q_n)$.

### Upper estimate

We first improve the reduction to bases. In any real central arrangement with a distinguished wall $H$, the number of chambers is at most twice the number of independent sets containing $H$. Induct on the number of walls starting with $H$ alone. Add any other wall $G$ last. Apply the induction hypothesis to the old arrangement with $H$ distinguished, and to its restriction on $G$ with $H\cap G$ distinguished. In lifting the latter independent sets, use $H$ itself to represent $H\cap G$ and adjoin $G$. The two families are disjoint, as only the second contains $G$. This proves the assertion by the chamber recurrence.

Write $I_j$ for the number of independent sets of size $j$ in our arrangement. Averaging the last bound over $H$ gives
$$
C_n\le \frac{2}{H_n}\sum_{j=1}^{n-1}jI_j.
$$
Each independent set of size $j<n-1$ has at least $\binom{n-2}3$ one-wall extensions. Indeed its common kernel contains a nonconstant vector $x$. Choose $a,b$ with $x_a\ne x_b$. For every triple $i<k<\ell$ of other labels, at least one of the walls
$$
x_a+x_i=x_k+x_\ell,\qquad x_b+x_i=x_k+x_\ell
$$
fails at $x$, hence gives an extension. Different triples produce different walls. Double-counting extensions gives $\binom{n-2}3 I_j\le (j+1)I_{j+1}$, so $\sum_j I_j\le(1+O(n^{-2}))B_n$ for large $n$. It follows that $C_n=O(n^{-3}B_n)$.

We next prove the more precise core estimate
$$
D_m=O\big(m^{-7/2}(A m^3)^m\big).
$$
Let $u=m-1$. Sample a uniform word of length $4u$ on the $m$ labels in which each label appears at least twice. Here we allow repetitions within a block. Let $X$ be the number of four-letter blocks containing a repetition. Each basis counted by $D_m$ with $s$ short walls has at least $u!8^{u-s}$ encodings into these words with $X=s$. Thus
$$
D_m\le\frac{W_m}{8^u u!}\mathbb E[8^X],
\qquad W_m=(4u)!\,[v^{4u}]f(v)^m.
$$
The unconditioned word count in Pittel–Sorkin, Lemma 7 (6), and the same slot argument as above give
$$
W_m=O\left(m^{-1/2}(4u)!\,\frac{f(z)^m}{z^{4u}}\right),
\qquad
\Pr(\text{any prescribed }j\text{ slot values})\le(K/m)^j
\quad(1\le j\le m/2).
$$
Indeed the saddle parameter for $4u/m$ is $z+O(1/m)$, so its replacement by $z$ in the word count costs a bounded factor. The slot proof now divides by $W_m$ itself, which also has the corresponding lower bound.

For $s\le s_0=\lfloor m/8\rfloor$, any $s$ specified blocks all contain repetitions with probability at most $(K_1/m)^s$. There are at most $6m^3$ assignments per block and the slot bound applies to $4s$ slots. Consequently
$$
\mathbb E\binom Xs\le \binom us (K_1/m)^s,\qquad
\Pr(X>s_0)\le\binom u{s_0}(K_1/m)^{s_0}.
$$
Expanding $8^X=(1+7)^X$ on $X\le s_0$ gives
$$
\mathbb E[8^X]\le (1+7K_1/m)^u+
8^u\binom u{s_0}(K_1/m)^{s_0}=O(1).
$$
By Stirling's formula, $(4u)!/(8^u u!)=O((32 e^{-3})^u u^{3u})$. The factor $m^{-3}$ from $u=m-1$ and the $m^{-1/2}$ from $W_m$ give the claimed power $m^{-7/2}$.

Finally apply the deletion bound summed over $m$. The term stopped at $\lfloor n/2\rfloor$ is exponentially smaller than $(U n^3)^n$ by the strict inequality already proved. For $c=m/n$ in any fixed sufficiently small closed neighborhood of $c_*$ inside $(1/2,1)$, Stirling's bound for the binomial coefficient gives
$$
\binom nm(n^3/2)^{n-m}D_m=O\big(n^{-4}(F(c)n^3)^n\big).
$$
Since $(\log F)''(c_*)=2/c_*-1/(1-c_*)<0$, one has $F(c)\le U\exp(-\eta(c-c_*)^2)$ there for some $\eta>0$. The sum of $\exp(-\eta(m-c_*n)^2/n)$ over integer $m$ is $O(\sqrt n)$ by comparison with a Gaussian integral. All other terms are exponentially smaller by the unique maximum of $F$ on $[1/2,1]$ and the entropy bound for $\binom nm$. We conclude that $B_n=O(n^{-7/2}(Un^3)^n)$, proving the upper estimate.

## Orders of higher sums

The argument extends to every fixed integer $k\ge2$. For $x_1<\dots<x_n$, let $R_{n,k}$ count the realizable strict orders of all $k$-subset sums. Let $R'_{n,k}$ count the strict orders of all sums indexed by multisets of size $k$, allowing repeated indices. Put
$$
q=2k,\qquad b_q=\frac{q}{2(k!)^2},\qquad
(q-z_q)(e^{z_q}-1)=qz_q,\qquad c_q=\frac{z_q}{q},
$$
where $z_q$ is the unique positive solution. Then
$$
\lim_{n\to\infty}\frac{R_{n,k}^{1/n}}{n^{q-2}}
=\lim_{n\to\infty}\frac{(R'_{n,k})^{1/n}}{n^{q-2}}
=e U_q,\qquad
U_q=\frac{b_q e^{-(q-1)c_q}}{1-c_q}.
$$

Here are the changes to the proof for $q\ge6$. Each of the two equality arrangements contains the walls equating sums on disjoint $k$-subsets. These have $\tau=\binom qk/2$ possible walls on each $q$-element support. All other walls have smaller support with a bounded number of possibilities per support. Coordinate equalities occur for $n\ge k+1$ by using a common set of $k-1$ other labels. Thus the chamber counts are $n!R_{n,k}$ and $n!R'_{n,k}$.

### Upper estimate

The total number of walls on $m$ labels is
$$
\frac{\tau}{q!}m^q+O(m^{q-1})
=\frac{b_q}{q}m^q+O(m^{q-1}).
$$
Each label belongs to $b_q n^{q-1}+O(n^{q-2})$ walls in the full arrangement. Again the rank is one less than the number of labels. Independent sets can be bounded by the basis count up to a bounded factor. Indeed the extension argument uses $q-1$ other labels in place of a triple, giving at least $\binom{n-2}{q-1}$ possible extensions. The degree-one deletion works unchanged. If a surviving equation was written with common summands, cancel them and pad the two sides with the same fresh labels. This is always possible since the surviving set has at least $2k$ labels for large $n$.

Among bases on $m$ labels with every degree at least two, those with at least $h_m=\lfloor m/\sqrt{\log m}\rfloor$ short walls number at most
$$
\binom{\lceil K m^{q-1}\rceil}{h_m}
\binom{\lceil K m^q\rceil}{m-1-h_m}
\le\exp\big((q-1)m\log m-h_m\log m+O(m)\big)
$$
for a sufficiently large constant $K$ by the binomial estimate. For the others encode the two sums in blocks of length $q$. Every full-support wall has $q!/\tau$ encodings, and for each shorter wall one may just fix a representative equation between two $k$-term sums. The resulting words have each label at least twice, so the same coefficient bound with $f(v)=e^v-1-v$ gives the core upper estimate
$$
m^{(q-1)m} A_q^m \exp(o(m)),\qquad
A_q=\frac{\tau}{q!}q^q e^{1-q}\frac{f(z_q)}{z_q^q}.
$$
Here $z_q f'(z_q)/f(z_q)=q$, which has a unique solution as before. In particular $(q-z_q)f(z_q)=z_q^2$.

For the surviving proportion $c=m/n\ge1/2$, the upper bound after taking $n$th roots and dividing by $n^{q-1}$ is, up to a factor $1+o(1)$,
$$
F_q(c)=(A_q c^{q-2})^c
\left(\frac{b_q}{1-c}\right)^{1-c}.
$$
Its logarithmic derivative is
$$
\log\frac{c^{q-2}(1-c)}{c_q^{q-2}(1-c_q)}.
$$
For $q\ge6$ one has $q-1/5<z_q<q$ since $e^{q-1/5}-1>q\,2^{q-1}\ge5q(q-1/5)$. Both inequalities hold at $q=6$ and follow by induction, using $e>2(q+1)/q$ for the first. Hence $1-c_q=z_q/(e^{z_q}-1)<2^{1-q}$. Thus $c^{q-2}(1-c)$ increases from $2^{1-q}$ to its maximum at $(q-2)/(q-1)$ before decreasing through its value at $c_q$. So $F_q$ is maximized at $c_q$, giving $U_q$ by substitution.

When deletion stops at $\lfloor n/2\rfloor$ the generic upper bound replaces $A_q$ by $e b_q/q$, giving
$$
b_q\sqrt{\frac{e\,2^{3-q}}q}.
$$
This is smaller than $F_q(1)=A_q$ because
$$
\frac{A_q}{e b_q/q}
=\left(\frac q{z_q}\right)^q e^{z_q-q}
\big(1-(1+z_q)e^{-z_q}\big)>0.9
$$
by $\log u\le u-1$ and $z_q>5.8$, while $\sqrt{q\,2^{3-q}/e}<0.9$ for $q\ge6$.

### Lower estimate

Take $m$ within one of $c_q n$. Apply the same Pittel–Sorkin theorem and counting lemma with row weight $q$ and $t=m-\lceil\sqrt m\rceil$. Including the $\tau$ choices of signs per support and dividing by $t!$ gives the core scale $(A_q m^{q-1})^m\exp(o(m))$ by the same factorial calculation. Each outside label has $\tau\binom{n-1}{q-1}\sim b_q n^{q-1}$ choices. The directed cycle bound still gives positive probability of acyclicity since $(q-1)(1-c_q)<(q-1)2^{1-q}<1/3$.

For a subset of $r$ rows with $p$ fixed outside pivots, a sum of weight at most $q$ allows pairing all but $q$ slots. The expected number of such subsets is at most
$$
\binom nr\binom{qr}q(qr)^{q(r-1)/2}
 n^{q(r+1)/2-p}(K/n)^{qr-p}
\le C n^{q/2}r^{q/2}
  \left(K'(r/n)^{(q-2)/2}\right)^r,
$$
taking a maximum over $p$ and using the same local slot bound when $qr\le m/2$. Starting at $r=2$ this sums to $O(n^{2-q/2})$ up to a sufficiently small positive multiple of $n$, by bounding the ratio of consecutive terms. Thus with probability $1-o(1)$ there are no such short subsets. Full row rank over $\mathbb F_2$ again leaves only $O(n^q)$ subsets in total with sum of weight at most $q$. A sample of $\lceil\sqrt n\rceil$ rows hits all the larger ones with probability $1-o(1)$. Deleting these rows costs $\exp(o(n))$ in the count.

The argument producing distinct flats uses only the full-support walls. If one more such wall lies in the row span, reduction modulo two forces the same support as a chosen wall. For different partitions, after adjusting the overall sign, half the difference is an integer vector with nonzero reduction of weight at most $q/2$, impossible in this span. Thus the reconstruction and flat count give $F_q(c_q)$ as a matching lower bound. Division by $n!$ finishes the proof.

## Supporting checks

The [deletion proof](../proofs/distance-deletion.lean) verifies the bound on the number of low-weight sums given injectivity and the existence of a small hitting set. It counts ordered samples with replacement, which gives the same sufficient bound. The [transfer proof](../proofs/distance-transfer.lean) verifies the reduction of integral vectors in the rational row span to the binary span via a minimal common denominator. The passage from real to rational span follows from the nonsingular minor in the argument above.

Run `python3 computations/distance_constants.py` from the repository root to reproduce the [rational bounds](../verification/distance-constants.txt) on the constants. The full asymptotic theorem is a written proof. Its probabilistic inputs, enumeration and limiting arguments have not been formalized in Lean.
