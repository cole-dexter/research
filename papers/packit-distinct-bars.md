# Perfect PackIt! games beyond the horizontal-bar threshold

[Public preprint (PDF)](packit-distinct-bars.pdf) · [LaTeX source](packit-distinct-bars.tex)

[arXiv-format manuscript (PDF)](arxiv/packit-distinct-bars.pdf) · [arXiv-format LaTeX source](arxiv/packit-distinct-bars.tex)

Co-authors and owners are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

**Theorem.** Let $w$ be a positive board width and put $q=\lfloor w/2\rfloor$. A perfect PackIt! game exists for every positive height
$$h\leq q+\left\lfloor\sqrt{w+1+(w\bmod 2)}\right\rfloor.$$
This gives a guaranteed range of heights extending beyond half the width by order $\sqrt w$ at both parities.

For the fixed-slope guarantee $w\geq 2h-c$, the greatest constant valid on every positive board is $c=5$. On the entire larger region $w\geq 2h-6$, the unique exception is the $6\times6$ board.

A perfect game using only horizontal bars exists exactly when $w\geq 2h-2$. Requiring the lengths also to be pairwise distinct gives the threshold $w\geq 2h-1$.

Either orientation of a rectangle may be chosen before applying these results. The unrestricted guarantee applies at every expansion gap. Garrison, Heule and Subercaseaux’s Conjecture 6 concerns the full class of rectangular boards, and their Theorem 13 establishes existence on boards of size $2\times(n^2/2)$ for even $n$. [PackIt! paper, §§2 and 5](https://doi.org/10.4230/LIPIcs.FUN.2024.14)

## The area schedule

On turn $t$, one places an axis-aligned rectangle of area $t$ or $t+1$. Write $T_j=j(j+1)/2$. If $T_K\leq hw<T_{K+1}$, a perfect game takes $K$ turns, since the possible total area in $j$ turns ranges from $T_j$ to $T_{j+1}-1$. Its gap $g=hw-T_K$ counts the expanded turns.

If all areas are distinct, an expanded turn cannot be followed by an unexpanded turn. On those two turns the area would repeat. Consequently the $g$ expanded turns form a suffix, and the full chronology consists of the integers from $1$ to $N=K+1$ in increasing order, with the single number

$$D=T_{K+1}-hw=K+1-g$$

omitted. Because $0\leq g\leq K$, the omitted number belongs to $[1,N]$.

## The distinct-bar threshold

In a perfect game consisting of distinct horizontal bars, every length is an integer between $1$ and $w$. The total area is at most $T_w$. Thus $hw\leq w(w+1)/2$, giving $w\geq 2h-1$.

Conversely, suppose $w\geq 2h-1$. We use Theorem 1 of Ando, Gervacio and Kano. For positive $N,h,w$, the interval $[1,N]$ contains $h$ pairwise disjoint subsets of sum $w$ exactly when $2h-1\leq w$ and $hw\leq T_N$. Here the first bound is our width assumption and $hw<T_N$ by the choice $N=K+1$. Apply their theorem and call the resulting subsets rows. [Ando, Gervacio and Kano, *Disjoint subsets of integers having a constant sum*, Discrete Mathematics 82 (1990), 7–11](https://doi.org/10.1016/0012-365X(90)90040-O)

The unused elements form a set $U$ of sum $D$. If $D$ belongs to $U$, positivity gives $U=\{D\}$. Otherwise $D$ is in a unique row. Replace it in that row by all the elements of $U$. This preserves the row sum and makes $D$ the only unused element. We now have $h$ disjoint rows of sum $w$ using exactly $[1,N]\setminus\{D\}$.

Arrange each row left to right as unit-height bars. Place the bars in increasing order of length. On turns before $D$ the bar has length $t$, and from turn $D$ onward it has length $t+1$. The rows cover the board exactly once, so every move is legal and the final move completes the game.

The Lean proof includes the sufficient direction of Ando, Gervacio and Kano’s theorem and the conversion from equal-sum subsets to a chronological game with exact cell coverage. [Formal verification](../notes/packit-distinct-bars.md)

## All horizontal perfect games

A horizontal bar has height one. Its area, which equals its length, never exceeds $w$. Consequently a game of horizontal bars lasts at most $w$ turns. Through turn $w-1$ the largest possible lengths are $2,3,\dots,w$, and on turn $w$ the only length that fits is $w$. This bounds the area of every horizontal game, including one that ends earlier, by
$$2+3+\cdots+w+w=\frac{w(w+3)}2-1.$$
If $w\leq 2h-3$, this is strictly less than $hw$. Such a board therefore cannot have a perfect horizontal game.

At the remaining boundary $w=2h-2$, the smaller board with $h-1=w/2$ rows meets the distinct-bar threshold. Its area $w^2/2$ lies between $T_{w-1}$ and $T_w$, with the upper inequality strict, so it takes exactly $w-1$ turns. Play that game on the first $h-1$ rows. On turn $w$, put a single unexpanded bar of length $w$ across the last row. This construction also covers the smallest boundary board, $2\times2$, with chronological lengths $2,2$. Together with the distinct-bar theorem, it proves that a perfect horizontal game exists exactly when $w\geq2h-2$.

## The optimal additive guarantee for unrestricted rectangles

**Theorem.** Every positive board with $w\geq 2h-5$ admits a perfect game. Among guarantees of the form $w\geq 2h-c$ for all positive $h,w$, the greatest integer $c$ is five.

The horizontal classification handles $w\geq2h-2$. On the next three widths, use a strip of height two together with ordinary rows. A pair of entries in an ordinary row denotes bars of those lengths. The same placement may be ordered by its listed areas because the rectangles already partition the board.

* **Odd widths $w=2q+1$.** For $q\geq1$, split the two-row strip into rectangles of widths $q$ and $q+1$. They have areas $w-1,w+1$. Add the $q-1$ ordinary rows $\{i,w-i\}$ for $2\leq i\leq q$. Those pairs use the integers $2,\ldots,w-2$. One further full-width row completes the board of height $q+2$, where $w=2h-3$. The chronological areas are $2,3,\ldots,w+1$, so every turn expands. Two full-width rows instead give height $q+3$, where $w=2h-5$. The areas are $2,3,\ldots,w,w,w+1$. Expand through turn $w-1$ and use ordinary areas on the last two turns. At $w=1$ the required boards of heights two and three are filled by one domino or by vertical bars of lengths one and two.
* **Even widths $w=2q$.** For $q\geq2$, split the two-row strip into rectangles of widths $q-1$ and $q+1$, with areas $w-2$ and $w+2$. Place a full-width row and the $q-1$ ordinary rows $\{i,w-i\}$ for $1\leq i<q$. This fills a board of height $q+2$, where $w=2h-4$. The ordinary rows use $1,\ldots,w$ except $q$. Insert the additional area $w-2$ in the sorted list and append $w+2$. Moves before turn $q$ are unexpanded, moves $q$ through $w-3$ expand, moves $w-2$ through $w$ are unexpanded, and the last move expands. At $q=2$ the middle expansion interval is empty. The remaining $2\times3$ board fits vertical bars of lengths one and two in one column and a length-three bar in the other.

For sharpness, Garrison, Heule and Subercaseaux give the $6\times6$ board. Its area is $36=T_8$, so all eight turns must be unexpanded. A rectangle of area seven has one side of length seven and cannot fit. This board meets $w=2h-6$ and defeats every guarantee with $c\geq6$. The formal theorem `optimal_additive_guarantee` proves the equivalence between the universal board guarantee and $c\leq5$. [Original $6\times6$ obstruction, p. 14:5](https://doi.org/10.4230/LIPIcs.FUN.2024.14)

## The first width beyond the universal guarantee

**Theorem.** If $w\geq2h-6$, a perfect game exists exactly when $(h,w)\ne(6,6)$.

It remains to consider $w=2h-6$. Put $w=2q$ and $h=q+3$. The cases $q=1,2$ transpose to boards already covered by the universal guarantee. The case $q=3$ is the $6\times6$ obstruction.

For $q\geq4$, take one full-width row and the rows $\{i,w-i\}$ for $1\leq i<q$ with $i\ne2$. These occupy $q-1$ rows. Split each of the two remaining height-two strips into rectangles with the following widths.

| Strip | Widths | Areas |
|---|---|---|
| First | $q+1,\ q-1$ | $w+2,\ w-2$ |
| Second | $q+1,\ 1,\ q-2$ | $w+2,\ 2,\ w-4$ |

The unit rows use every area in $[1,w]$ except $2,q,w-2$. The strips restore $2$ and $w-2$ and supply $w-4,w+2,w+2$. Play all areas in increasing order. Relative to $1,\ldots,w$, the missing $q$ and extra $w-4$ expand precisely turns $q$ through $w-5$, an empty interval if $q=4$. After turn $w$, the two areas $w+2,w+2$ are legal on turns $w+1,w+2$. The rectangles fill all $q+3$ rows, giving the claimed classification on the larger region.

## An even-width family with a growing excess of rows

**Theorem.** At every positive even width $w=2q$, a perfect game exists for every positive height
$$h\leq q+\left\lfloor\sqrt{2q+1}\right\rfloor.$$
The allowed excess $h-w/2$ grows without bound. The construction uses as many height-two strips as the height requires.

The horizontal theorem covers $h\leq q+1$. Otherwise write $h=q+r+1$ with $r\geq1$. For $1\leq j\leq r$ set $b_j=\lceil j/2\rceil$, $A_0=0$ and $A_j=2\sum_{t=1}^j b_t$. Summing the pairs of equal consecutive values of $b_t$ gives $A_r=\lfloor(r+1)^2/2\rfloor$. The height bound is equivalent to $A_r\leq q$.

Use one full-width row and all complementary rows $\{i,w-i\}$ for $1\leq i<q$, except those indexed by $A_1,\ldots,A_{r-1}$. The omitted indices are distinct and below $q$. This gives $q-r+1$ ordinary rows. For each $j=1,\ldots,r$, make a height-two strip with widths
$$q+b_j,\qquad A_{j-1}/2,\qquad q-A_j/2,$$
omitting the middle rectangle when $j=1$. These widths are positive for each included rectangle and add to $2q$. The $r$ strips thus fill the remaining $2r$ rows.

The areas in strip $j$ are $w+2b_j$, $A_{j-1}$ (when $j>1$), and $w-A_j$. The small and complementary areas restore each omitted pair $A_i,w-A_i$ for $i<r$. What remains is the list $1,\ldots,w$ with the missing $q$ replaced by $w-A_r$, followed by $w+2b_1,\ldots,w+2b_r$. Sort the first $w$ terms. Since $q\leq w-A_r$, turns $q$ through $w-A_r-1$ expand and the other turns through $w$ are unexpanded. On turn $w+j$, the area $w+2b_j$ equals the turn number for even $j$ or one more for odd $j$. This chronological ordering completes a perfect game.

## Odd widths and the combined region

**Theorem.** At odd width $w=2q+1$, every positive height $h\le q+\lfloor\sqrt{2q+3}\rfloor$ admits a perfect game.

The horizontal criterion covers $h\le q+1$. For $h=q+r+1$ with $r\ge1$, use the same $b_j$ and $A_j$ as in the even-width construction and put $B_j=A_j-1$. The bound on $h$ gives $B_r\le q$. Each $B_j$ is positive and odd, and successive values differ by at least two.

Keep the full-width row and the rows $\{i,w-i\}$ for $1\le i\le q$ except those indexed by $B_1,\ldots,B_r$. These give $q-r+1$ ordinary rows. Fill the remaining $2r$ rows with $r$ height-two strips. Strip $j$ has areas
$$w+2b_j-1,\qquad B_{j-1}+1\quad(j>1),\qquad w-B_j.$$
For $j=1$ omit the middle area. Each area is positive and even. They sum to $2w$, so dividing them by two gives widths that fill the strip.

The last areas restore all the missing complements $w-B_j$. The early schedule consists of $1,\ldots,w$ with the $r$ labels $B_j$ omitted and the $r-1$ labels $B_j+1$ supplied for $j<r$. On turns below $B_r$, expand precisely at the earlier labels $B_j$. From $B_r$ through $w-1$, expand on every turn. These choices give precisely those $w-1$ early areas. Play $w+2b_j-1$ on turn $w+j-1$ for $1\le j\le r$. This expands exactly the odd-indexed tail moves.

Equivalently, for every positive width $w$, writing $q=\lfloor w/2\rfloor$, the guaranteed heights include every positive $h\le q+\lfloor\sqrt{w+1+(w\bmod2)}\rfloor$.

## A 3-by-11 example

Here $K=7$, $g=5$, and $D=3$. Three disjoint pairs of sum 11 are $\{3,8\}$, $\{4,7\}$ and $\{5,6\}$, leaving $\{1,2\}$ unused. Exchanging that pair for 3 gives the following board.

| Row | Bar lengths from left to right |
|---:|---|
| 1 | 1, 2, 8 |
| 2 | 4, 7 |
| 3 | 5, 6 |

The chronological areas are $1,2,4,5,6,7,8$. They cover all 33 cells.

## How many rectangular shapes the theorem covers

Count each rectangular shape once by orienting it with $1\leq h\leq w\leq M$. At a fixed width $w$, precisely $\lceil w/2\rceil$ heights meet the distinct-bar threshold. Adding these counts in pairs gives

$$\sum_{w=1}^{M}\lceil w/2\rceil=\left\lfloor\frac{(M+1)^2}{4}\right\rfloor.$$

Removing the distinctness restriction adds one height at every even width, namely $h=w/2+1$. Thus the number admitting a horizontal perfect game is $\lfloor(M+1)^2/4\rfloor+\lfloor M/2\rfloor$. There are $M(M+1)/2$ shapes in total, and the fraction approaches $1/2$ in both cases. These counts concern games of horizontal bars. The unrestricted guarantee also covers three adjacent widths. The separate half-gap theorem applies to any shape satisfying $2g=K$. [Half-gap construction](https://github.com/cole-dexter/research/pull/2)

For $1\leq h\leq w\leq M$, the square-root theorem guarantees $\frac23 M^{3/2}+O(M)$ additional shapes beyond the horizontal-bar range. At each sufficiently large width the difference between the two height bounds is $\sqrt w+O(1)$, and comparison with the integral of $\sqrt x$ gives $\sum_{w=1}^M\sqrt w=\frac23 M^{3/2}+O(\sqrt M)$.
