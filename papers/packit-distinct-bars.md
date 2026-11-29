# Which rectangular boards admit a perfect horizontal game of PackIt!?

Co-authors and owners are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

**Theorem.** For positive integers $h,w$, the $h$-row, $w$-column board admits a perfect PackIt! game using horizontal bars if and only if $w\geq 2h-2$. If the lengths must also be pairwise distinct, the criterion is $w\geq 2h-1$.

Either orientation of a rectangle may be chosen before applying these results. Every board meeting the horizontal threshold therefore admits a perfect game with unrestricted rectangles, whatever its expansion gap. Garrison, Heule and Subercaseaux’s Conjecture 6 concerns the full class of rectangular boards, and their Theorem 13 establishes existence on boards of size $2\times(n^2/2)$ for even $n$. [PackIt! paper, §§2 and 5](https://doi.org/10.4230/LIPIcs.FUN.2024.14)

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

Removing the distinctness restriction adds one height at every even width, namely $h=w/2+1$. Thus the number admitting a horizontal perfect game is $\lfloor(M+1)^2/4\rfloor+\lfloor M/2\rfloor$. There are $M(M+1)/2$ shapes in total, and the fraction approaches $1/2$ in both cases. This count is over rectangular shapes. The separate half-gap theorem applies to any shape satisfying $2g=K$. [Half-gap construction](https://github.com/cole-dexter/research/pull/2)
