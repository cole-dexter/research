# Long domino-respecting paths and fractional packings of crossings

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this research note.

[MathOverflow 509392](https://mathoverflow.net/questions/509392) asks for the length guaranteed by an arbitrary partial packing of dominoes on a square grid. A path uses side-adjacent cells without repetition. If it visits either cell of a domino it must traverse that domino as a step. We count cells.

For arbitrary packings on either parity of board, we prove a second result below. There is a probability distribution on respecting crossings for which every tile has probability at most $4/n$ of being used, giving fractional packing number at least $n/4$. The first result concerns long individual paths in the following regime.

**Theorem.** For $n\ge 10^6$, if at most $n/100000$ cells of an $n\times n$ board are uncovered, there is a respecting path with at least $n^2/(2\cdot 10^8)$ cells. Both parities of $n$ are allowed.

This gives the quadratic order of growth for every sequence of packings with $o(n)$ uncovered cells, and even up to a fixed small multiple of the side length. The constants are deliberately conservative. The result leaves the unrestricted [Left to Solve problem](https://lefttosolve.com/p/mo-509392) open. This is a written proof without Lean verification.

[domotorp’s answer](https://mathoverflow.net/a/516798) establishes the full-tiling result via a theorem of [Chekuri, Ene and Pilipczuk](https://chekuri.cs.illinois.edu/papers/dir-edp-planar-sidma.pdf). We use the ideas of balancing the boundary and joining nested directed cycles by crossing paths from that answer. To handle uncovered cells we prove the requisite cycle and crossing bounds directly. The key estimate controls repeated windings of a walk in the planar dual by selecting cycles with disjoint ranges of depth.

## A directed grid with bounded imbalance

Use the grid of cell centers, checkerboard colored, embedded with unit edges. Start every edge with multiplicity one. On each side in order, add one to the multiplicities of edges joining consecutive pairs $1,2$ then $3,4$ and so on. For odd $n$ leave the last position on each side unpaired. The weighted degree at $v$ is $4-\delta_v$, where $\delta_v\ge 0$ and $\sum_v\delta_v\le 4$.

Let $a_e$ be this multiplicity. Give each prescribed domino edge direction from black to white and capacity $4-a_e$. Orient all other edges from white to black with capacity $a_e$. All capacities belong to $\{1,2,3\}$. At a covered black cell the outgoing capacity minus incoming capacity equals $\delta_v$. At a covered white cell it equals $-\delta_v$. Uncovered cells have imbalance of absolute value at most four. For $k$ uncovered cells, write

$$
 B=\sum_v|\operatorname{outcap}(v)-\operatorname{incap}(v)|
 \le 4k+4\le n/20000 .
$$

Every directed simple path traverses the prescribed domino of each internal vertex, since at a covered vertex the domino edge is the unique incoming edge or the unique outgoing edge. Only the endpoints may be incomplete. Deleting each endpoint that is paired but did not traverse its domino yields a respecting path, losing at most two cells.

## Dual distances and nested cycles

Every directed grid edge separates a left face and a right face. In the planar dual charge its capacity to cross from left to right, and zero to cross from right to left. Keep parallel dual edges. Let $f$ be a central square face and $o$ the unbounded face. We claim that the larger of the two directed distances satisfies

$$
 D=\max\{d(f,o),d(o,f)\}\ge n/50 .
$$

Take a shortest simple dual path each way, and concatenate them to a closed walk of cost $S\le2D$. Split this walk at repeated vertices into simple cycles, allowing a trip along an edge and immediately back. Exactly one cycle contains $o$. For any of these cycles $C$, write $\ell(C)$ for the number of edges and $c(C)$ for the cost. For a simple Jordan cycle the paid and unpaid crossings give the two directions of a primal cut. Their total capacity is at least $\ell(C)$, and the absolute difference of the two capacities is at most the sum $b(C)$ of the absolute imbalances on the enclosed side. Hence

$$
 \ell(C)\le 2c(C)+b(C).
$$

For a trip out and back the same inequality holds with $b(C)=0$. For the cycle through $o$ we can always use $b(C)\le B$.

Measure depth by the distance to the boundary of the square of grid vertices. At the center of $f$ it is at least $n/2-1$. Draw the finite dual edges as straight unit steps between square centers. For an edge incident to $o$, retain the half step to the grid boundary. The resulting trace from $f$ to the boundary covers the entire interval of depths from zero to the depth at $f$.

For each cycle avoiding $o$ choose an interval centered at the depth of one of its vertices and of radius $\ell(C)$. This contains the depths of the cycle and of all enclosed grid vertices. Indeed the bounded region lies in the bounding box of the cycle, and depth is 1-Lipschitz in the maximum norm. For the cycle through $o$ the finite trace, including the two half steps, covers a depth interval of length at most $\ell(C)$.

Select intervals for cycles avoiding $o$ greedily in decreasing order of length, keeping an interval if it is disjoint from all those already kept. Tripling each selected interval about its midpoint covers every discarded interval. The selected cycles have disjoint sets of enclosed grid vertices, so their $b(C)$ sum to at most $B$. Counting the cycle through $o$ separately gives

$$
 n/2-1
 \le 6\sum_{C\ \mathrm{selected}}\ell(C)+\ell(C_o)
 \le 12 S+7 B
 \le 24 D+7 B .
$$

Here $C_o$ denotes the cycle through $o$. This proves the distance claim.

Take distances from the starting face of the direction realizing $D$. For each integer $0\le j<D$ color a face low if its distance is at most $j$, and high otherwise. A primal edge separating low and high must have the low face on its left, since the dual step from right to left costs zero. These boundary edges form a balanced directed subgraph. Indeed the changes from low to high and from high to low alternate around each grid vertex. Split the edges into simple directed cycles. At least one encloses $f$, since any dual path from $f$ to $o$ crosses the boundary an odd number of times.

The distances of adjacent faces differ by at most three. Around a primal vertex the spread is at most six, since at most two face steps suffice between any incident faces, including the exterior. Consequently choosing one enclosing cycle at each level $0,7,14,\ldots<D$ gives pairwise vertex-disjoint cycles. By planarity they are nested. Their number is at least $D/7\ge n/350$.

## Crossing paths and assembly

Set $r=\lfloor n/800\rfloor\ge n/1000$. Take $2r$ such cycles in order from outside to inside, and use the outermost $r$ of these, denoted $C_1,\ldots,C_r$. A vertical ray from the center of $f$ upwards meets the $r$ unused inner cycles at different horizontal edges in different rows. These intersection points lie strictly inside $C_r$. The horizontal line through each therefore meets $C_r$ at a grid vertex. From such a vertex, the horizontal route to the left board boundary must meet $C_1$, possibly at the boundary itself. This gives $r$ edge-disjoint undirected routes between $C_r$ and $C_1$.

Every cut separating the vertex sets of $C_1$ and $C_r$ has undirected capacity at least $r$. The two directed capacities differ by at most $B$, so the forward capacity from the outer to the inner side is at least $(r-B)/2\ge r/4$. By integral max-flow min-cut there are at least $r/4$ directed paths counted with multiplicities, from $C_1$ to $C_r$, respecting the edge capacities. Use simple paths, truncating between their last start on $C_1$ and first arrival at $C_r$. At most twelve of these paths use any one vertex, by the sum of incident capacities.

Begin at any vertex of $C_1$. At stage $i<r$ mark on $C_i$ the last intersection of each crossing path with this cycle. There are at least $r/48$ distinct marks. Follow the cycle in its directed order from the current vertex to the last mark encountered before completing a lap. This uses at least $r/48-1$ edges. Now follow the corresponding crossing path until its first subsequent hit on $C_{i+1}$. This adds at least one edge. Between these two hits the connector lies strictly inside $C_i$ and strictly outside $C_{i+1}$, by the choice of last and first intersections. Thus it cannot revisit any earlier part of the constructed path. This also shows why the crossing paths need only bounded congestion.

After $r-1$ stages the directed simple path has at least $(r-1)r/48$ edges. Trimming the two ends if necessary leaves at least $(r-1)r/48-1\ge n^2/(2\cdot10^8)$ cells, proving the theorem.

## A limitation of this orientation

Match each black cell vertically to the white cell immediately above whenever possible. There are $n$ uncovered cells on the two extreme rows. A directed simple path in the chosen orientation traverses each internal domino upwards and cannot step down immediately afterwards. Uncovered cells are sources or sinks. Thus the directed paths have only linear length. The unrestricted problem allows reversing the order of traversal after passing an uncovered cell, so this example limits the method alone.

The remaining sections give a connectivity result for arbitrary packings on even boards and a separate obstruction to constructions using narrow strips.

## A matching construction for partial domino packings

Let $n\ge 2$ be even. Regard each prescribed domino as a tile and each uncovered cell as a one-cell tile, called a monomer. Any two tiles can be joined by a simple domino-respecting path. At a starting domino either order of its cells is possible. In particular, choosing tiles containing opposite corners gives a path with at least $2n-1$ cells.

Following the boundary construction in the [full-tiling answer on MathOverflow](https://mathoverflow.net/questions/509392), duplicate the edges joining consecutive pairs of boundary cells $(1,2),(3,4),\ldots,(n-1,n)$ along each of the four sides. The resulting grid multigraph is 4-regular and every nontrivial edge cut has size at least four. For $n=2$ this is a doubled square. For $n\ge4$, a cut of size at most three would have at most three mixed rows and columns combined, since each mixed line contributes a distinct crossing edge. A pure row and a pure column exist and lie on the same side. The opposite side lies in the product of the mixed rows and mixed columns, so has at most two cells. A singleton has cut size four and a pair shares at most two edges, giving a cut of size at least four.

Replace each monomer by two twins joined by an internal edge. Replace each grid edge by all edges between the copies of its endpoints, leaving each domino cell as a single vertex. Let $M$ be the perfect matching consisting of the twin edges and one copy of each prescribed domino edge.

### A distribution of respecting circuits

Give each original edge of the doubled grid total weight $1/4$, shared equally among its copies, and each twin edge weight $1/2$. The incident weights sum to one at every vertex. For a separated pair of twins the internal edge crosses the cut, and every common neighbor lies opposite exactly one twin. Thus the cut receives $1/2$ from the internal edge and $1/2$ from the external edges of that pair. A nontrivial cut separating no twins projects to a grid cut of size at least four, so also has weight at least one.

In particular every odd cut has weight at least one. By Edmonds’ perfect matching polytope theorem, these weights are the edge marginals of a random perfect matching $P$. The nontrivial components of $M\mathbin{\triangle}P$ are alternating cycles on whole tiles. A two-edge cycle can only exchange parallel copies of the same prescribed domino edge and may be discarded. On every longer cycle collapse the twin edges. Each participating tile occurs once and each participating domino is traversed through its prescribed edge.

An expanded four-edge cycle through two dominoes gives an ordinary grid square. One domino and one monomer would give a triangle, impossible in the grid. Two monomers give a doubled link between adjacent cells, which can be traversed once as a path. Longer expanded cycles collapse to simple grid cycles since they contain at least three distinct tiles and the grid is bipartite. Thus each grid edge joining distinct tiles occurs in the resulting circuits with expected multiplicity $1/4$ per original edge of the doubled grid, counting a doubled monomer link twice. In particular every adjacency between distinct tiles belongs to some such circuit.

### Joining two tiles

The graph of tiles joined by grid adjacencies is connected. For distinct starting and ending tiles, choose a shortest chain of available circuits from the starting tile to the ending tile, with consecutive circuits sharing a tile. The circuits may come from different matchings. Nonconsecutive circuits are disjoint by minimality.

Traverse the first circuit from the starting tile, choosing the desired order at a starting domino. On each circuit stop at the first tile shared with the next circuit, or at the ending tile on the last circuit. At that shared tile switch to the next circuit, traversing the tile just once. The incoming edge fixes the entry cell of a domino, and either direction of traversal is available on the new circuit, so one direction continues through the prescribed edge. At a monomer either direction works. A doubled monomer link simply leads to its other endpoint. Continue until reaching the ending tile, including all its cells. Each earlier segment stopped at its first contact with the following circuit, and all more distant segments are disjoint. This proves simplicity. If both specified tiles coincide, the tile alone suffices.

The path between opposite corners has at least $2n-2$ steps by grid distance. This proves a linear lower bound on even boards. The construction leaves open how to force a quadratic number of cells in a single path.

## A simultaneous obstruction to horizontal and vertical strips

For $n=4m$ with $m\ge2$, one partial domino packing forces every left-to-right respecting path to meet more than $n/8$ rows and every bottom-to-top respecting path to meet more than $n/8$ columns. Paths are simple, use side-adjacent cells, and must traverse any domino they meet in one step.

Divide the checkerboard into $4\times4$ blocks of size $m\times m$. Index block rows $i$ upwards and block columns $j$ rightwards from $0$ to $3$. Mark a block V if $j-i\equiv0,1\pmod4$ and H otherwise. Simultaneously pair each black V cell upwards and each black H cell rightwards whenever the neighboring cell exists and has the same block type, including across block boundaries. Each white cell has at most one possible partner.

Suppose a left-to-right path lies in $h\le m$ consecutive rows. They fit in two adjacent block rows $i,i+1$ with $0\le i\le2$, including when only one is needed. Both are V in block column $i+1$. In this $m$-wide, $2m$-high rectangle only bottom-row whites and top-row blacks can be uncovered. The strip meets at most one of these rows.

Let $L,R$ be the rectangle’s extreme cell columns. End a segment just before the first step beyond $R$, or at the path’s endpoint if $R$ is the board edge. Start it just after the last visit to a column left of $L$ before that end, or at the original start if $L$ is the board edge. The segment crosses the rectangle within the strip. Both cuts, when present, are horizontal, so they preserve every vertical domino.

Consecutive uncovered cells along the segment would have opposite colors since only complete dominoes intervene. Hence at most one occurs, leaving at most two runs of dominoes. Within each run all entry cells have the same color, so all dominoes are traversed in the same vertical direction. A step against that direction would revisit the preceding cell. Each run therefore contains at most $h-1$ dominoes. With $d$ dominoes and at most one uncovered cell, at most $d$ steps can change column. Thus $m-1\le d\le2(h-1)$, giving $h\ge(m+1)/2>n/8$. For $h>m$ this is immediate.

For a vertical crossing, adjacent block columns $j,j+1$ share type H in block row $i\equiv j-2\pmod4$. Interchanging rows and columns gives the same bound. Reversing paths covers the opposite directions. The construction rules out narrow axis-aligned crossings while leaving the unrestricted path-length question open.

## Numerical checks

The [C++ program](../computations/domino_dual.cpp) checks the imbalance inequality and the stronger dual estimate $n/2-1\le 12S+7B$ on every generated board. It also records whether the larger directed distance reaches $n/50$. These small tests exercise the distance argument. The path theorem above follows from the proof and concerns much larger boards.

From the repository root run

```sh
g++ -O2 -std=c++17 computations/domino_dual.cpp -o domino_dual
./domino_dual
```

Each line of the [recorded output](../verification/domino-dual.txt) gives $n$, the number of random trials, and seven groups. The groups cover a randomized tiling with at most one uncovered cell, deletion of one or two dominoes, those same deletions followed by moves of the uncovered cells, and both fixed staggered vertical packings. Each group gives the minimum and maximum of $D$, the two distances at a minimum, and the number of trials with $D<n/50$. The staggered packings are checked once per size.

All 8,600 randomized cases at the twenty selected sizes from 10 through 257 have $D\ge n/50$. Some smaller cases with deletions have $D=0$. In both staggered packings, $D=0$ at every size tested.

## Fractionally packing crossings in arbitrary partial packings

**Theorem.** For every packing on an $n\times n$ board with $n\ge8$, there is a probability distribution on simple respecting left-to-right paths such that each tile is used with probability at most $4/n$. A tile means a prescribed domino or a single uncovered cell. Thus there is a fractional packing of total weight at least $n/4$ with unit tile capacities. The same holds for bottom-to-top paths.

In particular, any set meeting every respecting crossing has at least $n/4$ tiles. More generally, for arbitrary nonnegative costs $z_T$ on tiles, some crossing costs at most $(4/n)\sum_T z_T$. Assigning each tile its number of cells yields a respecting crossing with at most $4n$ cells. The fractional packing does not by itself give linearly many disjoint paths.

### A balanced auxiliary graph

On each of the four board sides in clockwise order double the boundary edges joining positions $1,2$, then $3,4$, and so on. When $n$ is odd leave the last position on each side unpaired and add one auxiliary vertex $o$ joined to the four corners. The resulting multigraph is 4-regular.

Every nontrivial cut has at least four edges. Otherwise the total number of mixed rows and mixed columns would be at most three. A pure row and a pure column exist, and all pure lines are on the same side. Every board cell on the other side lies at the intersection of a mixed row and mixed column, so at most two board cells are there. One cell has degree four, and two share at most two edges. Including $o$ on their side cannot reduce the cut since at most two of its four neighbors are there. The cut isolating $o$ also has size four.

Replace each uncovered cell by two twins joined by an edge. Keep each covered cell as one vertex, and keep $o$ single if present. Replace each old edge by all links between the copies of its endpoints. Give each original edge weight $1/4$ shared equally among its links, and each internal twin edge weight $1/2$. Denote these weights by $Q$. Each vertex has incident weight one. Every nontrivial cut has weight at least one under $Q$. For a cut splitting no twins this follows from the previous paragraph. For a split pair the internal edge contributes $1/2$, and each neighbor is opposite exactly one twin, so the links of the pair contribute another $1/2$.

Each tile now has exactly two vertices, its ports. Let $M$ pair each tile's two ports, choosing just one copy of a doubled domino edge. Thus $M$ covers all vertices other than $o$.

### Two roots and the odd cuts

Set $\lambda=4/n$. Start with edge weights $(1-\lambda)\mathbf1_M+\lambda Q$. Add two new vertices $L,R$. If $o$ exists, remove it and redirect its links from left corners to $L$ and from right corners to $R$, retaining their weights. Each of the four corner cells then has total link weight $1/n$ to its corresponding root.

For each row, consider its leftmost and rightmost cells, skipping the four corners if already handled. For each such cell join its corresponding root to **both** ports of its tile by edges of weight $1/(2n)$ each. Decrease the weight of that tile's $M$ edge by $1/(2n)$. If a tile occurs twice, perform both operations. These changes keep incident weights at the ports equal to one, and the incident weight of each root is also one. A given tile is charged at most twice. Since every $M$ edge has $Q$ weight at least $1/4$, it retains weight at least $1-4/n+(4/n)(1/4)-1/n=1-4/n$.

For any cut the operation involving both ports never decreases its weight. If the tile is split, exactly one of the two new links crosses and exactly offsets the decrease on the matching edge. Otherwise the decreased edge does not cross.

Consider an odd cut in the resulting graph.

* If the roots are on the same side, put $o$ on that side in the original graph when applicable. An odd number of tiles is split. Therefore both $M$ and $Q$ contribute at least one before taking the convex combination. The subsequent changes cannot reduce the cut.
* If the roots are separated, an even number of tiles is split. If at least two are split, the retained matching edges alone contribute at least $2(1-4/n)\ge1$.
* If the roots are separated and no tile is split, each row contributes at least $1/n$. If either extreme cell of that row lies opposite its root, its root links contribute $1/n$. Otherwise the row contains a grid edge crossing the cut, whose links have total weight at least $\lambda/4=1/n$. Contributions used by different rows are disjoint, even when their boundary cells belong to the same tile, because each row has its own root links.

The number of vertices is even. We have verified nonnegativity, degree one at each vertex and weight at least one on all odd cuts. By Edmonds’ perfect matching polytope theorem these weights are the edge marginals of a random perfect matching $P$. See J. Edmonds, [Maximum matching and a polyhedron with 0,1-vertices](https://doi.org/10.6028/jres.069B.013), 1965. One can merge parallel edges and then restore the chosen edge randomly in proportion to weights.

### Extracting a crossing

The symmetric difference $M\mathbin\triangle P$ has degree one at each root and degree zero or two elsewhere. Its unique path component runs from $L$ to $R$ and alternates between edges of $P$ and edges of $M$. It visits each participating tile in its entirety exactly once. Remove the roots and collapse each twin edge on the path to its uncovered cell. The result is a simple respecting path whose first tile touches the left side and whose last tile touches the right side.

If the first cell is off the left boundary, the first tile is a horizontal domino traversed toward that boundary. The next tile then starts on the boundary, since a step back into the board would revisit the first cell. In this case discard the entire first domino. Apply the analogous rule at the right end. As $n\ge8$ the two operations cannot interfere. The resulting respecting path starts on the left side and ends on the right.

For a tile $T$ to occur on the extracted path, its chosen edge $M_T$ must be absent from $P$. This event has probability at most $4/n$ by the lower bound on the retained edge weight. Scaling the distribution by $n/4$ proves the theorem.

### Transfer from ordinary linkages

Fix disjoint sets $A,B$ of tiles. Suppose there are $k\ge8$ vertex-disjoint ordinary grid paths joining cells of $A$ to cells of $B$. They need not respect the dominoes. Then respecting paths starting in $A$ and ending in $B$ admit a fractional packing of weight at least $k/4$ for even boards and $(k-2)/4$ for odd boards. The endpoint tiles are free to vary within the two sets.

Write $q=k$ in the even case and $q=k+2$ in the odd case. Repeat the construction using $\lambda=4/q$. In place of the boundary cells use the two endpoints of each given ordinary path. At its starting tile join $L$ to both ports by links of weight $1/(2q)$ each, subtracting $1/(2q)$ from the tile's matching edge, and do the same at its ending tile with $R$. By vertex disjointness no tile incurs this charge more than twice.

For odd boards, replace each scaled link to $o$ by two links of half its weight, one to each root. Call these links exceptional. They have total weight $4/q$, equally split between the roots, so each root now has incident weight one in both parities.

As before, every matching edge retains weight at least $1-4/q$, and the proof for odd cuts works unchanged except when the roots are separated and no tile is split. Each ordinary path then contributes at least $1/q$ via its own terminal links or an edge crossing the cut. Different paths use distinct contributions. In the odd case exactly half the exceptional weight also crosses, so the total is at least $k/q+2/q=1$ then, and at least $k/q=1$ in the even case.

Extract the alternating path from a random perfect matching as above. For odd boards, condition on using no exceptional links. The probability of this event is at least $1-4/q$, by the sum of the exceptional edge marginals. The resulting respecting path has the required endpoint tiles, and each tile has conditional probability at most $(4/q)/(1-4/q)=4/(k-2)$ of appearing. For even boards the bound is $4/k$ without conditioning. Scaling the corresponding distributions proves the transfer.

### Many different crossings with bounded congestion

Call the maximum number of the chosen paths through any tile the congestion. For fixed integer $h\ge 2$, one can choose $\Omega_h(n^{1-1/h})$ **distinct** crossings with congestion at most $h$. Also, one can choose $\Omega(n)$ distinct crossings with congestion $O(\log n/\log\log n)$.

To see both assertions, sample $m$ independent left-to-right paths from the distribution above. A pair of sampled paths can coincide only if the second contains the first tile of the first path. Conditional on the first path this has probability at most $4/n$. Thus the expected number of identical pairs is at most $2m(m-1)/n$. The expected number of choices of a tile and $h+1$ sample indices all using that tile is at most
$$
n^2\binom{m}{h+1}(4/n)^{h+1}.
$$
Delete a sample from every identical pair and every such overloaded tuple that survives to its turn. The remaining paths are distinct and meet the congestion bound.

For fixed $h$, set $m=\lfloor c_h n^{1-1/h}\rfloor$ with $4^{h+1}c_h^h/(h+1)!\le1/4$. The expected loss is at most $o(m)+m/4$. For the second assertion, set $m=\lfloor n/8\rfloor$ and $h=\lceil 3\log n/\log\log n\rceil$ for large $n$. The first expectation is at most $m/4$, and the second is at most $n^2 2^{-h-1}/(h+1)!=n^{-1+o(1)}$ by Stirling's formula. In both cases some sample retains at least $m/2$ paths for large $n$. This argument allows paths to share tiles and leaves the existence of linearly many pairwise disjoint respecting crossings open.
