# The greatest triangulation count at three prescribed projection counts

Cole Dexter and GPT 6.2 Astra · technical note · December 2, 2026

Here $\tau(A)=|A|+I(A)-2$, with $I(A)$ the number of occupied sites strictly inside the hull. For the application to the original conjecture see the [hexagon theorem](three-direction-hexagon.md).

For any finite noncollinear real planar set, let a,b,c be one less than the number of levels in three pairwise nonparallel directions. Change affine coordinates and scale the projections to x,y,x+y. Relabel so c is the largest parameter. The sharp largest possible triangle count is
```
2ab                                  if c≥a+b,
2ab−j²−(d−j)²                       if c<a+b,
where d=a+b−c and j=floor(d/2).
```
The feasible triples are exactly the positive integer triples with c≤(a+1)(b+1)−1 under this ordering.

For a vector u transverse to every hull edge and every level direction, let A_u consist of the points which move inside the hull on an infinitesimal positive step along u. Then |A_u|+|A_(−u)|=τ(A). Each interior point contributes twice. The extreme hull vertices for the projection transverse to u contribute zero; every other boundary point contributes once.

Each of the three projections loses its extreme level on the side toward which u moves. In particular A_u lies in the product of a retained x-levels and b retained y-levels, and has at most c allowed sums. The cardinality rearrangement used at this point is classical. Partition the ordered a×b grid into increasing chains of lengths a+b−1−2i, for i from zero to min(a,b)−1. One construction takes the left column and top row, then repeats on the remaining rectangle. The sums strictly increase along each chain. Hence |A_u|≤N=Σ_i min(c,a+b−1−2i). In the dominant case N=ab. In the triangle case N=ab−floor(d²/4), by summing the positive integers d−1,d−3,… .

When d is odd in the strict triangle case, a chain has length exactly c. Take generic directions with x-component positive and y-component negative, giving x+y components of opposite signs. Their two retained x,y grids coincide. If both cardinalities attain N, all entries of that c-chain must be occupied in both sets, requiring c distinct sum values in the intersection of two allowed sum lists. That intersection has only c−1 entries because opposite extreme sums were removed. Thus some u gives at most N−1 and its antipode gives at most N. This yields τ≤2N−1, the stated bound. For even d or in the dominant case, the direct antipodal sum gives τ≤2N.

For sharpness in the triangle case use all lattice sites of [0,a]×[0,b] between j≤x+y≤j+c. Both corner cuts have integral legs j,d−j no longer than either rectangle side. All three level counts are as prescribed, every corner is integral, and Pick gives the stated triangle count. In the dominant case let X={0,…,a} and Y={0=y₀<…<y_b} with integer successive gaps between 1 and a+1 totalling c−a. The grid-capacity bound is exactly what permits these choices. Then X+Y={0,…,c}, and X×Y has τ=2ab by its number of occupied interior and boundary points. Necessity of the capacity bound follows by injection into the product of the first two projections.

## Prior results and verification

Remark 16 of the original triangulation paper gives the sharp bound $\max(a,b,c)\ge\sqrt{2\tau(A)/3}$ and the saturated affine regular hexagon equality examples. The result here fixes all three projection counts individually. [Original paper, Remark 16](https://arxiv.org/pdf/1812.04117#page=14)

Lev's rearrangement theorem, and Lemma 2 and Proposition 1 of Lev and Pinchasi, bound the number of solutions of $x+y=z$ in three finite subsets of the reals. Nenadov, Sudakov and Tyomkyn describe the corresponding row, column and diagonal extremum. These results concern cardinality. Counting the two opposite infinitesimal directions above accounts for occupied hull sites; in the odd case their common chain supplies the half-unit correction to the triangulation count. The examples prove sharpness for every feasible triple. [Lev](https://doi.org/10.1006/jcta.1998.2878) · [Lev and Pinchasi](https://doi.org/10.4064/aa163-2-3) · [Nenadov, Sudakov and Tyomkyn, appendix](https://doi.org/10.1017/S0305004119000203)

The proof received independent mathematical review. [Exact examples and small-grid replay](../../checks/planar-triangulation/three_direction_hexagon.py)
