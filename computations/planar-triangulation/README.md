# A finite search for the planar discrete Brunn–Minkowski conjecture

Böröczky, Matolcsi, Ruzsa, Santos and Serra conjectured that finite noncollinear planar sets satisfy
`√T(A+B) ≥ √T(A) + √T(B)`. Here `A+B` is their Minkowski sum and `T(S)` counts the triangles in a triangulation using every point of `S`. This directory contains three bounded searches over integer coordinates. All 8,421,186 candidate visits satisfied the inequality. The repository manuscript gives a proof for arbitrary noncollinear finite planar sets. [Original paper, *Discrete & Computational Geometry* 64 (2020), 396–426](https://doi.org/10.1007/s00454-019-00131-9) · [Proof and verification materials](../../papers/planar-triangulation-inequality.md)

## Reproduce the search

Run `./run.sh` with a POSIX shell, a C++20 compiler and Python 3.10 or newer. Set `CXX` to select the compiler. The script builds all four executables in a temporary directory, runs the searches, checks the resulting counts, and removes the temporary directory. It uses only the C++ and Python standard libraries. The program prints both point sets immediately if it finds a violation.

## Exact test and completion

The checker uses `T(S) = 2|S| − b(S) − 2`, where `b(S)` counts every occupied point on the boundary of the convex hull, including points between its vertices. For a given integer height, the extreme intersections of segments between occupied row endpoints give the rational endpoints of the hull slice. Integer numerators and positive denominators determine which occupied points lie on the boundary. The top and bottom supporting rows contribute all their occupied points.

Put `a=T(A)`, `b=T(B)`, `c=T(A+B)` and `d=c−a−b`. A violation occurs exactly when `d<0`, or when `d≥0` and `d²<4ab`. Equality holds exactly when `d≥0` and `d²=4ab`. The decision uses signed integer arithmetic. The program also uses a floating-point relative difference to rank *positive* cases for display. Each search stays within twelve rows and 64 columns, where the integer comparisons fit in 64 bits.

Each seed fixes the actual sumset `C=A+B`. A missing lattice point in the strict interior of the hull of `A` is eligible when all its translates by `B` already belong to `C`. Adding it preserves the hull and the sumset and raises `T(A)` by two. The same test applies on the other side. A left and a right addition conflict when their sum lies outside `C`. The program includes all additions free of conflicts. For every subset of the remaining left additions it takes all compatible right additions. This tests a candidate at least as demanding as every feasible completion of that seed. The prescribed run completes every conflict enumeration. The implementation aborts if its explicit bit-mask or subset-enumeration limits would be exceeded.

## Search families

| Family | Seed visits after filtering | Candidate visits after completion | Seeds admitting additions | Equality visits | Triangle counts at closest positive relative difference |
| --- | ---: | ---: | ---: | ---: | --- |
| Three rows of width four | 2,140,352 | 2,140,352 | 1,092,021 | 0 | 8, 12, 40 |
| Unequal and tilted rows | 1,899,824 | 1,901,336 | 1,784,985 | 4 | 160, 104, 522 |
| Removed sums in pairs of dilated triangles | 4,379,111 | 4,379,498 | 1,107,937 | 6,004 | 12, 70, 140 |

A visit counts an occurrence during enumeration. Different seeds, deletion choices and translations may lead to the same pair.

1. **Three rows.** Enumerate every subset of a four-column, three-row grid that occupies every row, has minimum horizontal coordinate zero, contains an interior point and has at least four points. This gives 2,086 shapes. Test every unordered pair with distinct hulls.
2. **Unequal and tilted rows.** Deterministically generate two million indexed pairs with three to six rows per set. The endpoints vary by bounded integer slopes, a bend, and an optional endpoint adjustment on one row. Ten occupancy patterns preserve the endpoints and allow internal holes or alternating residue classes. Related pairs can share shape parameters. Discard oversized shapes, lower-dimensional sets, parallelogram hulls, identical hulls and pairs with both summands supported only on their respective boundaries. The exact parameter ranges, order of generation and fixed SplitMix64 seed are in `rows.cpp`.
3. **Removed sums.** Start with the lattice points of the triangle with vertices `(0,0),(b,0),(u,h)` and its positive integral dilate of factor `s`, using `1≤b≤8`, `0≤u≤9`, `2≤h≤5` and `(s+1)h≤10`. This gives 640 eligible ordered dilate pairs. Forbid one sum coordinate or two distinct coordinates at Manhattan distance at most two. Each coordinate must have at most five representations, with at most nine representations in total. For each design, choose one endpoint to delete from each representation. Recompute the sets and their actual sumset before completion. The 63,873 designs include both single and double deletions of sum coordinates. After translating each surviving lowest occupied row to height zero, exclude degenerate sets, sets with fewer than four points, parallelogram hulls, identical hulls and pairs with no interior points in either summand.

## Independent verification and equality

The Python oracle constructs convex hulls by a monotone-chain algorithm and classifies points by the signs of oriented edge determinants. It forms sumsets as explicit sets of ordered pairs. It independently checked the integer counts, hull boundaries, interiors and eligible additions on 4,285 input pairs and reproduced all three displayed positive examples. The smallest displayed relative difference in these families occurs at `(160,104,522)`, with exact squared margin `258²−4·160·104=4`.

The four equality visits from the tilted rows give four distinct unordered pairs of row masks. The 6,004 equality visits from the deleted-sum designs give 518 distinct unordered pairs of row masks. This deduplication preserves the coordinates and identifies a pair with its interchange. Every equality pair in those two searches has homothetic convex hulls, and each summand includes every point of its hull in its translated common lattice. All four tilted-row pairs and 516 deleted-sum pairs are saturated in the full integer lattice. The remaining two deleted-sum pairs are saturated in a common lattice of index two. These are instances of the equality construction in the original paper.

The independent checks are in `oracle_geometry.py`, `verify.py`, `oracle.cpp` and `equality.py`. The last script recomputes the exact equality on every deduplicated pair, compares primitive hull coordinates, and uses greatest common divisors of planar determinants for the sublattice test.
