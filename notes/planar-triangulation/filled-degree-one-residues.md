# Filled degree-one residues and two-step interior saturation

**Cole Dexter and GPT 6.2 Astra · technical note**

Let P be a triangle with lattice vertices in a planar lattice Λ and normalized double area d. For an integer l≥1 let B be a subset of the lattice sites of lP containing the three vertices. Write a lattice point in homogeneous barycentric coordinates as n+α, where n has nonnegative integer entries and each entry of α is in [0,1). The possible fractional triples form a group of d classes. Their degrees, the sums of their coordinates, are 0, 1 or 2. Suppose B contains **every** lattice site of lP in every nonzero class of degree one. The zero class and every class of degree two can have arbitrary omissions.

For k≥1 put $C_k=B+(kP)_\Lambda$. The following conclusions hold when d>1.

1. Every nonzero class in (l+1)P is full after one addition.
2. Every strict interior lattice site of (l+k)P belongs to Cₖ when k≥2. At k=1 the same assertion holds if at least one edge of P is nonprimitive.
3. Count each missing strict interior site twice and each missing boundary site once. This weighted deficit never increases as k grows, including the first addition to B. Consequently the planar triangulation inequality holds for all k.

The [earlier coarse-grid condition](coarse-triangle-samples.md) fills strict sites of the **zero** class instead. The present conclusion allows every nonvertex site of that class to be absent. It complements the [partial-occupancy variance estimates](triangle-residue-expansion.md). All conclusions concern the homothetic inputs indicated here. [Source conjecture](https://doi.org/10.1007/s00454-019-00131-9)

## One addition

For a degree-one class α, its input lattice sites are the triples n+α with Σn=l−1. Adding one of the three corners supplies every n′+α with Σn′=l. For a class γ of degree two, the representative γ itself is a lattice point of 2P. A lattice polygon has the integer decomposition property: a unimodular triangulation partitions it into simplices in which every degree-two lattice site is a sum of two vertices. Thus γ=α+β for lattice sites of P. Every coordinate of γ is less than one, so neither summand can contain an integer corner coordinate or produce a carry. Both summands are nonzero raw degree-one representatives. To fill a general output n+γ with Σn=l−1, use n+α from B and β from P. This proves the first assertion, including sites on the physical boundary.

A strict zero-class output is an integer triple n with all three entries positive. If β is any degree-two representative, its coordinates are positive, and its negative fractional representative α has degree one and α+β=(1,1,1). If n is missing, then the strictly interior input site n−(1,1,1)+β=n−α is missing. For fixed β this injects the strict zero-class output holes into the strictly interior input holes. If an edge of P is nonprimitive, choose instead a nonzero degree-one boundary class α and its negative β. Both have degree one and α+β has two entries one and the remaining entry zero. The site n−α in the full β class is an available input. Thus every strict zero-class output is occupied in this case. If d>1 and no degree-two representative exists, some nonzero class exists and every such class lies on an edge: a strictly positive degree-one class would have a degree-two negative. These alternatives cover every d>1.

On an edge of primitive lattice length L, a nonempty edge subset of B expands by at least L sites on adding the full edge interval of P. Its capacity also increases by exactly L, so its omissions do not increase. All three vertices are retained. Combining this boundary count with the strict-site injection proves the one-step deficit bound.

## Further additions and the source inequality

All nonzero classes are now full, so the first step can be repeated and its deficit bound iterated. Pick any nonzero degree-one class α (one exists when d>1). Its negative class β was full after the first step, whatever its degree. For a strict zero-class output at the second step, n−α lies in the preceding β class: α+β consists only of zeros and ones and n has all coordinates positive. Hence all strict interior sites are present from the second step onwards. Repeated sums by the sites of P lie in Cₖ and in fact give it by the integer decomposition property.

Let D be the initial weighted deficit and Dₖ the deficit after k additions. Pick's theorem and the occupied triangle count τ(X)=2I(X)+b(X)−2 give τ(B)=l²d−D, $\tau((kP)_\Lambda)=k^2d$ and τ(Cₖ)=(l+k)²d−Dₖ. Since Dₖ≤D and √τ(B)≤l√d, these imply τ(Cₖ)≥(√τ(B)+k√d)².

For d=1 the ordinary inequality still follows by applying the prior three-point theorem successively to the unimodular triangle's three sites. Its weighted deficit can increase. For instance B consisting of the vertices of 5P has deficit 24. The first sum has nine boundary sites, triangle count seven and deficit 29.

The weighted deficit comparison also glues when a lattice polygon has a hull-vertex triangulation whose triangles all have normalized area greater than one, and the indicated degree-one sites are present in each corresponding dilated tile. Input triangulations and the local sum triangulations agree along the two sides of every shared seam by face addition. Inserting the remaining global sum sites can only improve the count. Thus the polygon's total output deficit is at most its input deficit, giving the same square-root inequality without requiring equal tile densities. This statement concerns the total deficit; omissions on an internal seam can be physical interior holes of the whole polygon. [Seam argument](coarse-triangle-samples.md#polygonal-seams-and-verification)

For P=conv((0,0),(1,0),(4,101)) and l=7, keep its three dilated vertices and all nonzero degree-one sites, omitting all other input sites. The input weighted deficit is 2148. The first output has deficit 57 with 21 strict holes. The second has deficit 12 and all strict sites occupied. [Exact sumsets and checks of 2,418 further supports](../../checks/planar-triangulation/filled_residues.py)
