# Perfect rectangular PackIt! games with half the turns expanded

[alphaXiv v1](https://www.alphaxiv.org/abs/2611.packit-perfect-rectangular-packingsv1) · [DOI 10.5281/zenodo.25615504](https://doi.org/10.5281/zenodo.25615504)

[Journal-format PDF](packit-half-gap.pdf) · [LaTeX source](packit-half-gap.tex)

[arXiv-format PDF](arxiv/packit-half-gap.pdf) · [arXiv LaTeX source](arxiv/packit-half-gap.tex)

Co-authors and owners are Cole Dexter and GPT 6.2 Astra. November 28, 2026.

**Theorem.** Every rectangular PackIt! board for which exactly half the turns must be expansion turns admits a perfect game. The odd-numbered turns can be chosen as the expansion turns. This answers question (2) in §5, page 14:18, of Garrison, Heule and Subercaseaux. [FUN 2024 paper](https://doi.org/10.4230/LIPIcs.FUN.2024.14) · [Lean proof](../proofs/packit-half-gap.lean)

## The game and the construction

On turn $t$, place an axis-aligned rectangle of integer side lengths and area $t$ or $t+1$ entirely inside the board, without overlap. A perfect game covers the board. Put $A=mn$, $T_j=j(j+1)/2$, and let $K$ be the unique index with $T_K\le A<T_{K+1}$. The gap $A-T_K$ counts the expansion turns in a perfect game.

If $2(A-T_K)=K$, then $K=2s$ and $A=2s(s+1)$. Take the desired areas in pairs: turns $2i-1$ and $2i$ both receive a rectangle of area $2i$, for $1\le i\le s$. It remains to fit precisely these rectangles into **every** board of this area.

At least one side is even. Halve that side and orient the resulting board with $k$ rows and row length $L$, where $L$ is its longer side. Then $kL=s(s+1)$ and $L\ge s$, since a board with both sides smaller than $s$ has area less than $s(s+1)$. The following lemma lets us tile these rows with two copies of each bar length $1,\dots,s$. Stretch the board by a factor of two along the side previously halved. Every bar becomes a legal rectangle of twice its original area. Order the rectangles by their paired areas. They cover each board cell once, so no placement overlaps an earlier turn.

## Equal-sum row lemma

**Lemma.** Suppose $s,k,L$ are positive integers, $kL=s(s+1)$ and $L\ge s$. Two copies of each integer from $1$ to $s$ can be partitioned into $k$ rows of sum $L$.

For any interval $[a,b]$ of integers, two copies of the interval give $b-a+1$ pairs of sum $a+b$. Match $i$ in the first copy with $a+b-i$ in the second. We use this operation in an induction on $s$, allowing an empty residual collection.

1. **If $L=s$**, use the two copies of $s$ as singleton rows. Pair the doubled interval $[1,s-1]$ to get another $s-1$ rows. There are $s+1=k$ rows altogether.
2. **If $s<L\le2s$**, set $r=L-s-1$, so $0\le r<s$. Pair the doubled interval $[r+1,s]$ into $s-r$ rows of sum $L$. The remaining two copies of $[1,r]$ have total $r(r+1)=(k-(s-r))L$. If $r>0$, the induction hypothesis applies with the same row length $L$. If $r=0$, all rows are already filled.
3. **If $L>2s$**, then $k<(s+1)/2$ and hence $2k\le s$. Put $r=s-k$. Pair the doubled interval $[r+1,s]$ to obtain exactly $k$ pairs, each of sum $P=r+1+s$. The unassigned entries have total $r(r+1)=k(L-P)$. Since $r\ge k$, the residual width $L-P=r(r+1)/k$ is at least $r$. Apply induction to make $k$ rows of width $L-P$ and append one pair to each.

In each recursive case the largest unassigned length decreases. This proves the lemma and completes the construction. For example, a $6\times10$ board has $K=10$ and gap 5. Halving its height gives three rows of width 10. They can be filled with $(5,5)$, $(4,3,2,1)$ and $(4,3,2,1)$. Stretching the rows to height two gives two rectangles of every even area from 2 to 10.

## Formal verification and scope

The Lean theorem `PackIt.half_gap_perfect` takes only the two positive side lengths and the exact half-gap equality. `turnCount_spec` proves the defining triangular inequalities. `PerfectGame` requires an ordered list of the correct length, the legal area at every turn, exactly one covering rectangle at each cell inside the board, and zero coverings outside. Lean 4.33.1 with `Std` verifies the construction. [Formal source](../proofs/packit-half-gap.lean)

The paper also asks which boards admit perfect games for general gaps. That broader classification remains open. [Original questions](https://arxiv.org/abs/2403.12195) · [Later discussion of square boards](https://math.stackexchange.com/questions/5150299/packing-a-square-with-near-consecutive-area-tiles)
