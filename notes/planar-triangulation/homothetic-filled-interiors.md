# Homothetic lattice polygons with occupied interiors and arbitrary edge gaps

Cole Dexter and GPT 6.2 Astra (Codex). Technical note.

Let \(P\) be a two-dimensional polygon with vertices in a planar lattice \(\Lambda\). Let \(A\subset(kP)_\Lambda\) and \(B\subset(lP)_\Lambda\) contain the vertices and all strict interior lattice sites of their respective polygons. They may omit arbitrary sites along the open edges. For any positive integers \(k,l\),
\[
                 \sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)}.
\]
At unequal scales equality holds exactly when both sets fill their polygons. More is true for the output: **at unequal scales every strict interior lattice site is occupied** if \(P\) has at least four vertices or if \(P\) contains a strict interior lattice site. The only possible interior holes occur on the hollow triangles described below. There can be at most three, and the bound is attained.

The lattice and the positive homothety are common to both inputs. Translations of the sets do not affect the statement. More generally, for two positively homothetic lattice polygons, align corresponding vertices at zero. The ratio is rational by any corresponding pair of lattice edges. Writing that ratio as \(k/l\) in lowest terms expresses the two polygons as \(kP,lP\) for a lattice polygon \(P\), by Bézout's identity on the coordinates of each pair of corresponding vertices.

Böröczky and Hoffman give equality for two filled homothetic lattice polygons. The equal-hull case here follows directly from Böröczky, Matolcsi, Ruzsa, Santos and Serra, Theorem 2. At unequal scales their Theorem 7 covers a three-site summand. Earlier results assume that one summand is filled and either it is the larger polygon or the companion satisfies an edge-gap hypothesis. [Böröczky–Hoffman, p. 76](https://msp.org/involve/2015/8-1/involve-v8-n1-p07-s.pdf) · [Böröczky et al., Theorems 2 and 7](https://doi.org/10.1007/s00454-019-00131-9) · [Filled larger polygons](filled-homothetic-hulls.md) · [Filled polygons and boundary gaps](homothetic-boundary-mesh.md)

## Interior sites in a triangular tile

Swap the inputs so \(k<l\). Triangulate \(P\) using only its hull vertices. In a tile \(T\), write \(z=(z_1,z_2,z_3)\) for homogeneous barycentric coordinates relative to its three vertices, with \(\sum z_i=k+l\). For a lattice site these coordinates can be fractional. A lattice site on an internal seam of the dilated triangulation has two positive coordinates. The larger is \(>k\), since \(k+l>2k\). Subtracting the corresponding occupied \(k\)-vertex leaves a site strictly inside the \(l\)-seam and hence in the strict interior of \(lP\). All seams between tile interiors are therefore occupied.

Suppose all \(z_i>0\). If some \(z_i>k\), subtract the occupied \(k\)-vertex in that coordinate; the remainder is strictly interior to \(lT\). Otherwise every \(z_i\le k\), so each \(z_i\ge l-k\ge1\). If some coordinate is one, necessarily \(l=k+1\) and, up to permutation, \(z=(1,k,k)\). Assume now that \(\min z_i>1\).

- For \(k\ge3\), choose integers \(1\le a_i\le \lceil z_i\rceil-1\) with sum \(k\). All three upper bounds are at least one and their sum is at least \(k+l-3\ge k\). Thus \(a\) and \(z-a\) are lattice sites in the strict interiors of their respective tiles.
- For \(k=2,\ l=3\), subtract the occupied \(l\)-site \((1,1,1)\); the remainder is strictly interior to \(2T\). For \(k=2,\ l=4\), the only possibility is \(z=(2,2,2)\); no \(l>4\) is possible. If \(T\) is nonunimodular it has a nonvertex lattice site \(p\) by Pick's theorem. Its degree-one coordinates are all \(<1\). Then \(a=(1,1,1)-p\) and \(z-a\) are strict interior lattice sites.
- For \(k=1\) the condition \(\min z_i>1\) is impossible.

## The exceptional sites and their multiplicities

**The three sites at \(l=k+1,\ k\ge2\).** Take \(z=(1,k,k)\). If it is missing, all \(k-1\) sites \(a=(0,j,k-j)\) for \(1\le j<k\) are absent from \(A\), since their remainders are strict interior sites. The two \(B\)-sites \((1,k,0),(1,0,k)\) are absent as well, by subtracting the occupied \(k\)-vertices. These required omissions lie on all three tile edges. A tile of a polygon with at least four vertices has an internal edge whose relative interior is occupied, so a hole forces \(P=T\). For different positions of the small coordinate the \((k-1)\)-element lists for \(A\) are disjoint, as are the two-element lists for \(B\).

In fact, the lattice altitude \(h\) to the edge opposite the small coordinate must be one. If \(h\ge2\), the first integer lattice row parallel to that edge within \(kT\) has coordinate \(a_1=1/h\) and primitive length \((k-1/h)L>1\), where \(L\) is the lattice length of the edge in \(T\). The primitive normal is surjective on the lattice, so the open row contains a lattice site \(a\). It is strictly interior and each \(a_i<k\). Since \(0<a_1<1\), \(z-a\) is strictly interior too. This rules out the hole. A triangle of altitude one has no strict interior lattice point; its two edges incident to the opposite vertex are primitive. Thus if it is nonunimodular, only its unique long edge can give this kind of hole.

For completeness, at altitude one the following exact boundary test decides whether \(z=(1,k,k)\) is missing. It requires all four conditions.

1. The open edge \(a_1=0\) of \(kT\) contains no occupied \(A\)-site.
2. Both \(B\)-sites \((1,k,0),(1,0,k)\) are absent.
3. No \(B\)-site \((0,u,k+1-u)\) with \(1<u<k\) is occupied.
4. For each \(u\in\{1,k\}\), at least one of the two sites \((0,u,k+1-u)\) of \(B\) and \((1,k-u,u-1)\) of \(A\) is absent.

Indeed the integer row of a possible \(a\) has \(a_1=0\) or 1. The first case yields precisely conditions 1 and 2. In the second case \(b=(0,u,k+1-u)\), \(1\le u\le k\), and the \(A\)-complement is strict interior when \(1<u<k\). This gives conditions 3 and 4, allowing fractional \(u\).

**The centers at \((k,l)=(1,2)\) or \((2,4)\).** The candidate is \(z=(k,k,k)\). Its three splits using a \(k\)-vertex require three missing \(B\)-edge midpoints. Thus again \(P=T\). Every nonvertex lattice point \(a\) of \(kT\) has each \(a_i<k\), so \(z-a\) is strictly interior. Consequently the center is missing exactly when \(A\) consists of its three vertices and all three midpoints of \(lT\) are absent from \(B\).

For \(k=2\) this is possible only on a unimodular base triangle, as proved above. In this case it forces the three midpoint omissions of \(2T\) from \(A\). For \(k=1\) it is possible only if \(T\) has no strict interior lattice site. If \(T\) is nonunimodular, its nonvertex lattice sites include at least one omitted boundary site of \(A\). In the unimodular case \(B\) consists only of the three vertices of \(2T\). The output consists of all nine boundary sites of \(3T\), and \(\tau(A+B)=7>(1+1)^2=4\).

These lists give the stated universal bound of three. For a unimodular \(T\), take only vertices and strict interior sites at scales \(k,k+1\), with \(k\ge2\). All three sites \((1,k,k)\) and its distinct permutations are missing by the boundary test. All other strict interior sites are represented.

## Paying for the holes

Let \(V=2\operatorname{area}(P)/\operatorname{covol}(\Lambda)\). In a fixed hull, let \(D\) count missing boundary lattice sites once and missing interior sites twice. Pick and Euler give \(\tau(A)=k^2V-D_A\), and the same formula holds for \(B\) and the output at their respective scales. The number of missing output boundary sites is at most the sum of the missing input boundary sites. On an exposed edge, the one-dimensional inequality \(|X+Y|\ge |X|+|Y|-1\) gives exactly this bound; all vertices are occupied, so summing the edge deficits counts each omission once.

Let \(H\) be the number of missing strict output sites. Weighted arithmetic–geometric mean gives
\[
 (\sqrt{\tau(A)}+\sqrt{\tau(B)})^2
 \le (k+l)^2 V-D_A-D_B-\frac lk D_A-\frac kl D_B .
\]
Thus it suffices that \((l/k)D_A+(k/l)D_B\ge2H\). If \(H=0\), the inequality is strict for any omitted input site. Otherwise the disjoint lists above supply a strict surplus per hole.

- At \((1,k,k)\), \(k\ge2\), the \(k-1\) omissions from \(A\) and two from \(B\) give \((k+1)(k-1)/k+2k/(k+1)\ge17/6>2\).
- At \((2,2,2)\), the three required omissions from \(A\) give \(6>2\).
- At \((1,1,1)\) on a nonunimodular triangle, at least one omission from \(A\) and three from \(B\) give \(2+3/2>2\). The unimodular case was counted directly.

If both inputs are filled, these same arguments force a filled output and equality. This proves the unequal-scale assertions.

## An arbitrary smaller input at \(l\ge2k\)

Keep all strict interior sites of \(lP\) in \(B\), and allow arbitrary omissions in \(A\) subject to retaining the vertices of \(kP\). The seam argument still applies. When \(l>2k\), every strict tile site has a coordinate \(>k\), so the entire output interior is filled. At \(l=2k\) the only candidate is the tile center \((k,k,k)\). A missing center again forces \(P=T\), \(A\) to consist of its three vertices, and all three \(B\)-midpoints to be absent. The boundary estimate is unchanged, and \(D_A=k^2V-1\) in this exceptional case. Unless \(k=V=1\), the weighted allowance is at least \(2+3/2>2\); at \(k=V=1\) the nine-site count applies. This proves the same strictness and equality criteria at \(l\ge2k\). The argument in this section determines all possible strict interior holes at these ratios even with an arbitrary smaller input.

The classification and the counting inequality above are written proofs. The standard-library replay forms actual lattice sumsets, tests the boundary conditions including fractional edge positions, and checks the weighted inequalities and equality cases. [Exact checker](../../checks/planar-triangulation/homothetic_filled_interiors.py)
