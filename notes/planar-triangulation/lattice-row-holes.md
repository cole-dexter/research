# Counting holes between consecutive lattice rows in a sum of polygons

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

Let $P,Q$ be lattice polygons with $A=P\cap\mathbb Z^2$ and $B=Q\cap\mathbb Z^2$. Use any unimodular coordinates in which each polygon contains a lattice point at every integer height between its extreme heights. Translate their bottom heights to zero and write their respective heights as $r,s$. A polygon can have fractional section endpoints. We count the lattice sites of $P+Q$ missing from $A+B$.

**A sufficient geometric condition for complete addition.** Suppose each polygon contains a chord from a lattice site on its bottom to a lattice site on its top. If the horizontal displacement per unit height for both chords belongs to the same interval $[m,m+1]$, with $m$ an integer, then
$$
 (P+Q)\cap\mathbb Z^2=A+B .
$$
The same conclusion holds for **any finite number of such polygons**, with repetitions, in common lattice coordinates and with the same $m$. The triangulation conjecture follows for every pair of the resulting sums by Pick's theorem and the continuous planar Brunn–Minkowski inequality. Equality requires and suffices that the two output hulls be positively homothetic.

Haase, Nill, Paffenholz and Santos prove exact addition when one normal fan refines the other. The condition here can also apply when their fans are incomparable. For instance, take the polygons with cyclic vertices $(0,0),(4,1),(2,5),(-1,2)$ and $(0,0),(3,2),(4,7),(-1,4)$. Their bottom-to-top chords have displacements $2/5$ and $4/7$ per unit height, and every integer row in each contains a lattice site. Their sets of edge normals are incomparable. The argument below gives a quantitative criterion even when the chord condition fails. These results concern lattice-filled summands. [Haase–Nill–Paffenholz–Santos, Theorem 1.1](https://arxiv.org/pdf/0711.4393#page=2) · [Original triangulation conjecture](https://arxiv.org/abs/1812.04117)

## A bound from all the row intervals

Let $I_i=[L_i,U_i]\cap\mathbb Z$ be the horizontal coordinates on row $i$ of $A$, with integer endpoints. Write $J_j$ for the corresponding intervals of $B$. For sets of integers, subtraction below denotes the set of **all** differences. Define the intervals of possible single-step displacements
$$
 K_i=I_i-I_{i-1},\quad 1\le i\le r,\qquad T_j=J_j-J_{j-1},\quad 1\le j\le s.
$$
Write $H=|((P+Q)\cap\mathbb Z^2)\setminus(A+B)|$. Then
$$
 H\ \le\ \sum_{i=1}^r\sum_{j=1}^s \max\{0,\operatorname{dist}(K_i,T_j)-1\}. \tag{1}
$$
In particular, whenever each pair $K_i,T_j$ has distance at most one, the sum has every lattice site. This criterion requires only the endpoints of the input rows.

**Proof.** Fix an integer output height $k$. The smallest real abscissa at that height is obtained by minimizing the sum of the real left profiles of $P,Q$ over all real splits $y+(k-y)=k$. Both profiles are piecewise affine, with breakpoints only at vertex heights. There is a minimum at a split where at least one profile is at a vertex, allowing an extreme height as a breakpoint. That vertex is a lattice point, so the other section has integer height. It is occupied by hypothesis. Rounding its real left endpoint inward gives a decomposable site at the *least integer* abscissa of the output row. The same argument attains the greatest integer abscissa.

Between those endpoints, the represented sites are exactly the union of the integer intervals $I_i+J_{k-i}$ over valid splits. Connect the intervals for successive splits by inserting the missing integers strictly between them when disjoint. These insertions make the entire union an interval, including any previously omitted positions. The cost at the transition from $(i-1,j)$ to $(i,j-1)$ is $\max(0,\operatorname{dist}(K_i,T_j)-1)$, since the difference of the two sum intervals is $K_i-T_j$. Each transition occurs at exactly one output height. Summing gives (1).

All lattice sites on the actual polygon boundary decompose, independently of the hypothesis on intermediate rows. Indeed an exposed output edge is the sum of two parallel lattice faces, possibly with one face a point. Along a primitive edge direction their sites are full integer intervals and their lengths add. Thus **every omitted site has triangulation weight two**. Put $V_P=2\operatorname{area}P$, $V_Q=2\operatorname{area}Q$ and $M=\operatorname{area}(P+Q)-\operatorname{area}P-\operatorname{area}Q$. Pick's theorem and the planar triangulation formula give the exact equivalence
$$
 \sqrt{\tau(A+B)}\ge\sqrt{\tau(A)}+\sqrt{\tau(B)}
 \quad\Longleftrightarrow\quad H\le M-\sqrt{V_PV_Q}.
$$
Accordingly (1) supplies a sufficient test with explicit input data.

## A path joining prescribed extreme lattice sites

In a single polygon assume the bottom and top sites of a chord have integer abscissas $b,t$, with $0\le t-b\le r$. There exists a lattice path from the chosen bottom site to the chosen top site, with a rise of one and a horizontal step in $\{0,1\}$ at each move.

To see this, replace the intervals at the extremes by the prescribed singletons. For $i<j$ we have $L_i\le U_j$. In fact the chord at height $j$ is at least $b$, so $U_j\ge b$. Convexity bounds the real left endpoint at $i$ above by $\max(b,L_j)$, since $(b,0)$ and $(L_j,j)$ belong to the polygon; rounding inward preserves this integer upper bound. The bottom case follows directly. In the unimodular coordinates $x'=y-x$, the chord also has nonnegative horizontal displacement. The same reasoning gives $L_j\le U_i+j-i$. Now set
$$
 x_j=\max_{0\le i\le r}\{L_i-\max(i-j,0)\}.
$$
Each function in the maximum is integer-valued, nondecreasing, with differences at most one, and so is their maximum. The term at $i=j$ and the two inequalities give $L_j\le x_j\le U_j$. Thus the graph of $x_j$ is the required path, including the specified endpoints. Shearing by $x\mapsto x-my$ gives steps in $\{m,m+1\}$ whenever the original chord has slope in $[m,m+1]$.

For the two polygons, choose these steps in their respective row intervals $K_i,T_j$. With a shared $m$, their pairwise distances are at most one, and (1) gives exact addition. For the statement about any finite number of polygons, concatenate the two paths, first translating the first path by the second bottom site, then translating the second path by the first top site. Their union visits every height of the sum polygon and its total slope remains in $[m,m+1]$. Apply the two-summand result inductively.

## Chords with different slopes

Write the two chord slopes as $m+a/r$ and $n+b/s$, where $m,n,a,b$ are integers, $0\le a\le r$, $0\le b\le s$, and interchange inputs if necessary so that $m\le n$. Then
$$
 H\ \le\
 \begin{cases}
 0 & m=n,\\
 (r-a)b & n=m+1,\\
 (n-m-1)rs+rb-sa & n\ge m+2 .
 \end{cases}
$$
The paths use $a$ horizontal increments of size $m+1$ and $r-a$ increments of size $m$ in the first polygon. The second uses $b$ of size $n+1$ and $s-b$ of size $n$. Insert their pairwise step differences into (1). In adjacent bands only a pairing of $m$ with $n+1$ can cost one unit. In separated bands every difference has the same sign and the displayed sum follows. At an integral chord slope either band containing the slope can be used.

The argument is a written proof. The exact checker enumerates actual lattice Minkowski sums, validates the transitions and constructs paths for chosen extreme sites. The adjacent-split bound is attained in a family with quadratically many missing sites and a square of missing sites far from every boundary edge. [Exact checks](../../checks/planar-triangulation/lattice_row_holes.py) · [Nested example and scope](nested-row-holes.md)
