# Projections of a real six-point set with at least two interior sites

Cole Dexter and GPT 6.2 Astra · computational geometry lemma. All enumeration uses exact integers or rational Gaussian elimination on small finite sets; no coordinates of the input in the theorem are restricted to be rational.

**Theorem.** Let $B$ consist of six distinct noncollinear sites in the real plane, with at least two strictly interior to its convex hull, and with at most three on any line. Some direction parallel to a chord of $B$ gives five distinct projected heights which do not lie in any six-term real arithmetic progression. Together with Theorem 2 of [the scalar argument](sidon-projection.md), this proves the triangulation inequality for every six-site summand with four boundary and two interior sites and with no four collinear, against an arbitrary finite noncollinear companion. The [separate four-collinear argument](six-site-four-collinear.md) covers the complementary case and completes the entire four-boundary/two-interior split. The projection theorem also holds with three interior sites; the target triangle count for that split is larger.

Call a direction *simple* if exactly one of the fifteen unordered pairs of sites has that direction. This is equivalent to obtaining five distinct heights under projection along it. A simple direction is *narrow* if its five heights fit in six equally spaced slots. Assume towards a contradiction that every simple direction is narrow. We separate the possibilities by the number of simple directions. The complete standard-library checker is [geometry checker](../../checks/planar-triangulation/six_site_geometry.py).

### No simple direction

Sort the six points by their values under a generic real linear functional and label them $0,\ldots,5$ in increasing order. Rotate the direction of the functional by half a turn. At every event when two projections coincide, the order reverses within each tied block. All points in such a block lie on one line, so every block has length at most three. Each pair of sites has exactly one coincidence in the open half-turn. Thus the labels of each block must still be in their original relative order immediately before their reversal. The absence of simple directions means that at least two unordered pairs cross at each event. At the end the total order is reversed.

This enumerates a finite superset of all physically possible sweeps. From the current word of six labels, enumerate ordered compositions of 6 into parts of size 1, 2 and 3. Require $\sum_b\binom{|b|}{2}\ge2$ and the labels increasing inside each block. Reverse the blocks internally, keeping their order, and recurse. The inversion number strictly increases. Add all labels of the first and last block to a set of known boundary labels; at such an event their projected height is a supporting minimum or maximum. Initially mark the first and last labels. Every completed path from $012345$ to $543210$ visits at least five boundary labels. The exact counts are 28 paths with five distinct marked labels and 28 with six. Since $B$ has at most four boundary sites, this is impossible. No realizability of arbitrary enumerated paths is required; a real sweep must give one of them.

### Exactly one simple direction

Use it as horizontal. By the assumed narrowness, normalize heights by a translate and a nonzero scale to a five-element set $T\subseteq\{0,1,2,3,4,5\}$ containing zero. All such sets are enumerated, including the arithmetic case $\{0,1,2,3,4\}$. Choose the double height $z\in T$ (25 choices for $(T,z)$). Translation and horizontal rescaling put its two sites at $x=0,1$. A shear $x\mapsto x+c(y-z)$ then puts the site at the least *singleton* height at $x=0$. The ordered sites now have heights $(z,z,t_1,t_2,t_3,t_4)$ with the $t_i$ increasing and horizontal coordinates $(0,1,0,v_1,v_2,v_3)$ for three real parameters.

The remaining 14 chords have nonzero vertical differences. Their direction is specified by $(x_j-x_i)/(y_j-y_i)$, an affine linear form in the three $v$ variables. Distinct unordered chords indicating the same direction have equal form values. Since no additional direction is simple, every one of the 14 forms must have at least one partner. The checker multiplies all forms by 60, a common multiple of $1,\ldots,5$.

Begin with the whole parameter space. Reduce all 14 forms on the current affine subspace, using the same positive multiple for each row. If every resulting form is already repeated identically, record that entire subspace. Otherwise select a singleton form $f$. Any valid parameters in the current subspace lie in the union of the subspaces $f=g$, where $g$ ranges over the other reduced forms. If $f-g$ is a nonzero constant, the subspace is empty. Every remaining equation has a nonzero coefficient on a free variable; adjoin it and recurse. Canonical primitive integer row reduction identifies equivalent systems. Each newly adjoined equation drops the dimension, so the depth is at most three. When no partner is possible, that branch is empty. The checker selects a singleton giving the fewest possible next equations as an efficiency choice.

All five recorded systems are zero-dimensional. They all have $T=\{0,1,2,3,4\}$, $z=2$. An exact convex-hull and collinearity test gives the following complete list.

| $(v_1,v_2,v_3)$ | Strict interior sites | Largest collinear set |
|---|---:|---:|
| $(-1,0,2)$ | 1 | 3 |
| $(3/2,3/2,0)$ | 1 | 3 |
| $(0,3/2,3)$ | 1 | 3 |
| $(1/2,0,-1)$ | 1 | 3 |
| $(1/4,3/4,1)$ | 2 | 4 |

Thus this case is also impossible under the hypotheses.

### Two or more simple directions

Choose two distinct ones. Two corresponding transverse linear functionals are linearly independent. As both directions are narrow, a separate translation and rescaling of the values of each functional makes them a pair of affine coordinates in which all sites lie in $\{0,1,2,3,4,5\}^2$. Each coordinate has five distinct occupied values with minimum zero, exactly one occupied twice. This change of coordinates preserves convexity, line incidences, and the narrowness or width of each chord projection, because transverse functionals for the same direction are unique up to scale.

For each coordinate independently choose its set of five values and its repeated value. Sort the horizontal-coordinate multiset, and match it with each distinct permutation of the vertical-coordinate multiset. Discard repeated sites, fewer than two strict interiors, and four collinear. For each surviving tuple compute the determinant heights of every chord. At a five-height chord, normalize them by subtracting their minimum and dividing by their difference gcd. Such an integer height set is narrow precisely when the normalized maximum is at most five. Indeed, if an integer height set lies in six slots of a real progression of step $d>0$, its difference group is generated by $m d$ for an integer $m\ge1$, so its span in units of that generator is at most five. The converse uses the gcd as its own step.

Every retained tuple has a simple direction whose normalized diameter is at least six. The checker enumerates 60,680 qualifying encodings with two interior sites and 3,672 with three, with no failure. These are counts of encodings; distinct label assignments and affine normalizations can repeat the same geometric configuration. The reduction to this small grid applies to arbitrary real inputs under the contradiction hypothesis. This exhausts the possibilities and proves the theorem.

### Replay

Run `python3 -B checks/planar-triangulation/six_site_geometry.py` from the repository root. `check_none` enumerates permutations and boundary labels, `check_one` enumerates affine systems over the rationals and applies exact hull and collinearity tests, and `check_multiple` exhausts the normalized integer encodings. The scalar and triangulation transfer with $\tau(B)=6$ are proved and checked separately in [the row proof](sidon-projection.md) and [its exact checker](../../checks/planar-triangulation/six_site_heights.py).

An independent implementation enumerates unlabeled grid configurations and uses Cramer’s rule for the one-direction test. [Independent audit and rerun instructions](../../checks/planar-triangulation/six_site_audit/review.md)
