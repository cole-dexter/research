# Independent check of the six-point determinant-seven AP triangle

The proof in [the progression triangle note](../../../notes/planar-triangulation/six-triangle-progression.md) establishes
the triangulation inequality for every finite noncollinear real planar companion
of the specified six-point set. The calculations below use exact integers.

**Compression.** Horizontal fibers can have arbitrary real coordinates. A
pair of fibers with respective sizes m and n supplies at least m+n−1 sums at
its target height. Compression thus preserves the four inclusions in (1),
including both the strict-interior contributions. Nested input layers form
an initial segment. The telescoping identity (2) follows by shifting the
finite sums. At equality every nonnegative summand of (2) vanishes, giving
the two set equalities separately.

**Layer table.** The height sets T and R are integer subsets of [0,7].
Partition a real input P by its cosets modulo the integers, then split at any
successive gap greater than 7. Contributions of these pieces are disjoint
both in P+T and in (V+T)∪(P+R), so local costs add. Each nonempty piece
costs at least 7. This proves directly that any cost below 14 has a single
piece whose successive gaps all belong to {1,…,7}. For a single set the
minimum gains through size 4 are 4,5,6,7. Multiple pieces incur gain at
least 8. Appending further sites in increasing order gives a fresh maximum
after each addition. For the joint cost use the larger of the second
one-set gain and p+2−q, where p=|P|, q=|V|. Every case with q≥4 or p−q≥5
already costs at least 14. These alternatives exhaust p+q≥11. Below these
thresholds p≤7. Exhausting all integer gap tuples and all eligible V⊆P gives
the costs 7,8,9,10,11,12,13,13 for masses 1 through 8 and at least 14
thereafter. The only mass-3,4,5 minimizers are the normalized bit-mask pairs
(3,2), (3,3), (7,6). In all three the maximal occupied height belongs to V.

**Forced transitions.** [independent checker](progression.py) independently enumerates
the local configurations and optimizes all scalar first transitions through
budget 200. It verifies the manuscript's full 14-entry offset vector and
uniqueness at each violating budget. At budget g≥76, adding 14 to a candidate
with cost 14 gives H(g)−H(g−14)=g−14 exactly, where
H(g)=floor(((g−7)²+56)/28). All other moves of cost 14 have strictly smaller
gain. For a move costing 7 to 13 the unfloored increase exceeds 31, so the
rounding loss below one and the offset spread of two leave ample room.
The unused-unit move has unfloored increase greater than 4 and is strictly
suboptimal as well. This extends the calculation to all budgets.

**Geometric exclusion.** If the profile violated the bound, its first
transition would exhaust both cost and tail inequalities. The three terminal
profiles share a maximal height of P and V. At a preceding transition,
equality in the tail gives P=Q_next and V=W_next. Equality in the joint
local cost at the next layer gives Q_next=P_next+T and
W_next=(V_next+T)∪(P_next+R). As max T=7 and max R=3, the common maximum
of the child inputs advances by 7 to a common maximum of the parent inputs.
Iterating reaches layer zero where P comprises every occupied height but V
comprises only heights attained by strict interior sites. Its maximum
cannot be the largest height of the hull, a contradiction. Nonempty input
ensures g≥7, so taking the square root loses no sign information. This
proves the stated claim for every finite real companion in the specified
domain.

To replay the independent check, run `python3 progression.py` in this directory.
The author's C++ enumerator also compiles with `g++ -std=c++20 -O2` and
returns the reported values and three unique minimizers.
