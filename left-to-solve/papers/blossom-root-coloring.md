# How many colors can recursive blossom-root deletion use?

Cole Dexter (@cole-dexter) and GPT-6 via Codex

Co-authors and owners

[Manfred Weis’s question on MathOverflow](https://mathoverflow.net/questions/227370) proposes repeatedly removing blossom roots until the remaining graph is bipartite, coloring it, and using fresh colors recursively on the removed set. The choice of roots matters. On the same graph with $n$ vertices the procedure can use three colors or $n$ colors.

## Model and result

Consider finite simple graphs. In each round, while the current induced graph is nonbipartite, choose a simple odd cycle and delete one of its vertices as the root. Choose a matching afresh at each deletion. Color the remaining graph optimally with at most two colors, then recurse on the induced graph of the deleted vertices with a disjoint palette. The empty graph uses zero colors.

To see why these choices give blossoms, write the cycle as $v,u_1,\ldots,u_{2s},v$. The matching $u_1u_2,u_3u_4,\ldots,u_{2s-1}u_{2s}$ leaves $v$ exposed. Along the cycle the edges alternate except for the two unmatched edges at $v$. Conversely an alternating blossom of this form gives an odd cycle. The Lean definition uses the cycle characterization. The procedure here deletes the root and continues on the induced graph. It does not maintain a contracted search graph.

**Theorem.** Every finite graph admits a run. Every run gives a proper coloring. For each $n\ge 3$, the largest ratio of the number of colors used to the chromatic number, over all graphs of order $n$ and all legal runs, is exactly $n/3$.

### Existence and upper bound

A nonbipartite graph contains an odd closed walk. A repeated vertex other than the closing repetition splits the walk into two shorter closed walks, one odd. Repeating gives a simple odd cycle. Each deletion strictly decreases the number of vertices and leaves at least two vertices. Thus every nonempty round reaches a nonempty bipartite remainder. Recursion on the deleted vertices strictly decreases the input size. Disjoint palettes separate endpoints of every edge crossing between rounds.

Let $c$ be the number of colors used. Each round uses at most as many colors as the number of vertices it colors. These sets partition the input, so $c\le n$. For $\chi\ge3$ this implies $3c\le n\chi$. If $\chi\le2$, parity along a cycle precludes any root, so the first round is optimal.

### A family attaining the bound

Label the vertices $0,1,\ldots,n-1$. Partition them into the singleton $\{0\}$, the positive odd labels, and the positive even labels. Join two vertices exactly when their parts differ. The parts give a three-coloring and $0,1,2$ induce a triangle.

* **Three colors.** Delete 0, using the triangle through 1 and 2. The remainder is complete bipartite with both sides nonempty. It takes two colors. Recursing on the singleton takes one.
* **All $n$ colors.** Reserve the two largest labels $a,b$. Delete every positive vertex other than $a,b$. At each deletion a triangle consists of the chosen vertex, 0, and whichever of $a,b$ has opposite parity. Now delete 0 using the last triangle. Color the edge $ab$ with two colors. The removed vertices form precisely the same construction on $n-2$ labels. The base cases are one vertex and a single edge, so this execution spends one color per vertex.

For example, on seven vertices the successive colored sets can be $\{5,6\},\{3,4\},\{1,2\},\{0\}$. The alternative run colors all six positive vertices together and then colors 0.

## How much does the matching rule matter?

The following two observations are separate written arguments beyond the Lean theorem.

**One fixed matching per round still allows a linear loss.** Take $r\ge2$ layers of four vertices each. In each layer use labels 1 through 4 and just the edges $12$ and $34$. Between distinct layers join each vertex labeled 1 or 2 to both vertices labeled 3 and 4 in the other layer, in both directions between layers. Equal labels never meet, and the edge $12$ in one layer together with $34$ in another forms a clique of size four. The chromatic number is four.

Use the two edges of the last layer as the matching throughout the round. Each earlier vertex is an exposed root of a triangle with the opposite pair in the last layer. Delete all earlier vertices in any order. The last layer takes two colors. Recursing on the previous layers spends $2r$ colors on $4r$ vertices, giving ratio $n/8$. This matching need not be maximal.

**Insisting on an exposed root under a maximum matching can block the procedure.** Deleting a vertex exposed by a maximum matching preserves the matching number. If a whole round succeeds under this rule, a maximum matching of the remainder is also maximum in the original graph. The deleted vertices must be independent, since an edge between two of them would enlarge that matching. In particular such a round suffices for a three-coloring. The rule cannot even start on the complete graph on four vertices, where every maximum matching is perfect.

The original question specifies neither a distribution on choices nor a matching policy. The sharp bound concerns worst-case executions under the stated model. It does not determine an average over random choices or give a bound for every adaptation of Edmonds’s algorithm. The literature question remains separate. No claim of priority is made.

[Lean verification and submission status](../notes/mo-227370.md)
