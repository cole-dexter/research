# Four companion rows at a failure with collinear interior sites

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let A and B be finite noncollinear real planar sets. If all occupied strict interior sites of B lie on one line and A occupies at least five parallel lines in that direction, then the planar triangulation inequality holds. The boundary sites of B may occupy arbitrarily many parallel lines. A [follow-up proof](collinear-interior-summand.md) also settles the remaining companions on at most four rows. In particular, for B on just three parallel lines a counterexample could require at most four companion rows; after a normalization the only unequal height patterns of B remaining from this argument are 0,1,3 and 0,1,4, up to reflection. [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Cyclic height obstruction](cyclic-interface.md)

Write k for the number of occupied strict interior sites of B, b for its occupied boundary size, p=k−1, m=b+k, and t=τ(B)=b+2p. The [four-interior theorem](four-interior-summand.md) allows us to assume k≥5 and at least five interior sites in A. Put h=m−3=b+p−2. By [shared-difference rigidity](shared-difference-rigidity.md) and the [rank-three theorem](rank-three-pair.md), any strict failure occurs after separate translations in a common physical rank-two lattice. Take its primitive horizontal direction along the occupied interior sites of B and use unimodular coordinates in that lattice.

## A sufficient surplus of lattice area

Let V be the doubled lattice area of Q=conv B. Its difference from t equals the number of omitted lattice boundary sites plus twice the number of omitted lattice interior sites, by Pick's theorem. If Q has total lattice height at most two, then its occupied interior row and its two extreme rows give three equally spaced occupied levels, already settled. Otherwise a vertex of Q lies at least z≥2 lattice heights from the interior row. The closed horizontal segment joining the two outermost occupied interior sites is strictly interior to Q and has length at least p. Mixing this segment with the vertex with weight 1/z at the vertex gives a strictly interior closed segment one level away. Its length is at least p(1−1/z)≥p/2, so it contains at least floor(p/2) lattice sites. Every one is absent, since every occupied strict interior site belongs to the original row. Consequently
$$
                        V\ge t+2\lfloor p/2\rfloor\ge t+p/2=:d.
$$
This argument also covers arbitrary placement of the occupied boundary sites. For B occupying only three heights, one can alternatively obtain the same surplus by adding the areas of two trapezoids between its three occupied intervals. [Equally spaced line theorem](three-equally-spaced-lines.md)

## Removing the growth error in one step

Define F(g)=1+g(g−t)/(2t). We claim that for any nonempty finite test set S and any upper budget g≥|S+B|−|S|,
$$
                    g\ge 2t+p/4\quad\Longrightarrow\quad |S|\le F(g).
$$
The [universal envelope](exceptional-triangle-counts.md) bounds the mass of every nonempty suffix of a Laurent history at available budget s by F(s)+p/2. We use this for the two physical test sets A and its occupied interior, both in the common lattice. For the stated arbitrary test S, its occupied cosets may first be translated into that lattice preserving cardinal growth, as in the universal envelope.

Consider the first positive mass u and its charge c. Given extra budget, unused earlier charges may be discarded or retained in the tail budget s=g−c. The reserve property gives u≤s. If the tail has positive mass, its total budget is at least m−1=t−p. For c<d≤V, the [generic-pencil estimate](generic-pencil-growth.md) says u≤Σⱼ₌₁^∞ max(c−jh,0). Since h=b+p−2≥p+1 and 3h−d=2b+p/2−6≥p/2, only the first two terms can be positive. For c≤2h they give u≤c−h (u>0); otherwise u≤2c−3h. In either case
$$
             c<d \quad\Longrightarrow\quad u\le c-p/2 .
$$

For a positive tail, transfer its error to the first layer. When c<d, the hypothesis g≥2t+p/4 gives 2g−c−t≥2t, hence F(g)−F(s)=c(2g−c−t)/(2t)≥c≥u+p/2. When c≥d, use s≥u and s≥t−p. Then 2s+c ≥ 3t−3p/2 ≥2t and
$$
 F(g)-F(s)-u \ \ge\ F(g)-F(s)-s
            = \frac{(c-t)(2s+c)}{2t}\ge p/2 .
$$
In both cases the old suffix estimate proves the claim. For a single positive mass with c<d, the sharper charge gives u≤c−p/2≤t; if c≥d then u≤g−c≤g−t. Since g≥2t and F(g)−(g−t)=1+(g−t)(g−2t)/(2t), the same conclusion follows.

## Comparing the height count

Write T=τ(A), C=A+B, x=|C|−|A| and y=I(C)−I(A), where I counts occupied strict interiors. Let E=b(C)−b(A)−b be the nonnegative occupied boundary excess. The earlier [edge-excess estimate](edge-excess.md) gives 0≤E<2p at any strict failure. Thus 0<x−y=t−2p+E<t. If y≥2t+p/4, both this budget and x obey the sharper envelope, since the strict interiors of A enlarged by B are strict interiors of C. In particular
$$
 4tT\le 4t(F(x)+F(y)-2)
   =(x+y-t)^2+(x-y)^2-t^2\le (x+y-t)^2.
$$
As x+y−t>0 this proves the original inequality, so strict failure requires y<2t+p/4.

Let R be the number of occupied horizontal rows of A. Addition by the k collinear interior points H of B increases each nonempty horizontal fiber by at least p sites, hence U=|A+H|−|A|≥pR. Put h₀=2p−E. The second part of the edge-excess estimate at a strict failure gives
$$
       tp(R-1)\le t(U-p)<h_0 y-h_0^2/4\le 2py-p^2 .
$$
For the final inequality, subtract the middle expression from the right side to get (2p−h₀)(y−(2p+h₀)/4)≥0; ordered addition gives y≥m−1≥p. The upper bound for y yields R<5−p/(2t)<5.

If the three levels of B have incommensurable gaps, earlier work settles the source inequality. In the remaining unequal case normalize the heights to 0,a,D with gcd(a,D)=1. The [cyclic-interface theorem](cyclic-interface.md) forces every height residue modulo D to occur in A. Now D≤R≤4, leaving the stated two patterns. No inference about the geometric collinearity of arbitrary projected model sets is used.

[Lean verification of the high-budget charge transfer and the final strict row bound](../../proofs/planar-triangulation/FourCompanionRows.lean) uses Lean 4.33.1 and the pinned Mathlib. The lattice-area, curve-filtration, and geometric inputs are written arguments.
