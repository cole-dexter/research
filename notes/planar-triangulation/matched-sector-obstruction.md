# Matched angular sectors can omit enough sites to lose the triangulation bound

Cole Dexter and GPT 6.2 Astra · technical note

Matolcsi and Ruzsa asked whether \(\tau(A+B)\ge(\sqrt{\tau(A)}+\sqrt{\tau(B)})^2\) for arbitrary finite noncollinear planar sets. Here \(\tau(X)\) counts triangles when the triangulation uses every site of \(X\). For filled lattice polygons the input counts equal twice the lattice areas. The common-ray triangle theorem proves the conjectured bound for perspective triangles and for perspective quadrilaterals with an opposite pair of vertex rays by adding the contributions from corresponding angular sectors. Four rays already suffice for that method to fail in general. The examples below still satisfy the original conjecture. [Böröczky and Hoffman](https://doi.org/10.2140/involve.2015.8.75) · [Five-author paper, Conjecture 1](https://doi.org/10.1007/s00454-019-00131-9) · [Common-ray theorem](triangles-common-rays.md)

Let \(P,Q\) have interior lattice center \(0\) and counterclockwise vertices \(a_i u_i,b_i u_i\) on the same primitive rays. Put \(A=P\cap\mathbb Z^2,\ B=Q\cap\mathbb Z^2,\ C=A+B\). Denote by \(A_i\) the sites of the triangle with vertices \(0,a_i u_i,a_{i+1}u_{i+1}\), and define \(B_i\) likewise. The local sums \(C_i=A_i+B_i\) occupy their respective sectors. Write \(U=\bigcup_i C_i\). Gluing yields \(\sum_i\tau(C_i)\le\tau(U)\le\tau(C)\). The second count triangulates the full convex hull of \(U\) with its occupied sites. In the examples even this count lies strictly below the conjectured bound. Every site of \(C\setminus U\) needs an addition from different sectors.

## Strictly nested quadrilaterals with no parallel edges across the two inputs

Take the rays and radial lengths
\[
 (u_1,u_2,u_3,u_4)=((1,0),(0,1),(-1,-1),(8,-1)),\qquad
 a=(12,12,1,1),\quad b=(8,1,12,13).
\]
Replace \(a\) by \(ka\). At \(k=14\) all vertices of \(Q\) lie strictly inside \(P\). Each listed ray gives a genuine vertex of each polygon, and no edge of either polygon is parallel to an edge of the other. The two examples with five rays below use
\[
 ((1,0),(0,1),(-1,0),(0,-1),(2,-1)),\qquad
 a=(9,9,1,1,1),\quad b=(2,1,1,9,9).
\]
The five-ray inputs are strictly nested at \(k=10\).

| Rays | \(k\) | \(\tau(A)\) | \(\tau(B)\) | \(\sum_i\tau(C_i)\) | \(\tau(U)\) | \(\tau(C)\) | \(|C\setminus U|\) | Missing lattice sites in \(\operatorname{conv}C\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 177 | 1,528 | 2,731 | 2,743 | 4,681 | 975 | 21 |
| 4 | 14 | 34,692 | 1,528 | 50,584 | 50,752 | 78,430 | 13,923 | 21 |
| 5 | 1 | 102 | 192 | 564 | 573 | 690 | 63 | 0 |
| 5 | 10 | 10,200 | 192 | 13,092 | 13,182 | 14,352 | 630 | 0 |

Every \(C_i\) in the table contains *all* lattice sites of its own convex hull. For the nested four-ray example its four counts are \(30{,}920,6{,}396,6{,}444,6{,}824\). The exact shortfall test gives
\[
 \bigl(50{,}752-34{,}692-1{,}528\bigr)^2
     -4(34{,}692)(1{,}528)=-858{,}480 .
\]
For example, the vertex \((104,12k-13)\) of the full sum arises from the second vertex of \(P\) and the fourth vertex of \(Q\). It belongs to none of the four matched local sums. For the smaller five-ray example the corresponding squared shortfall is \(-495\). These checks distinguish a loss caused by the angular restriction from holes within the local sums.

## An infinite family where the retained sites fall short

For the four rays fix \(a=(n,n,1,1)\) and \(b=(8,1,n,n+1)\), with \(n\ge12\). The determinants of cyclic neighbors are \(d=(1,1,9,1)\). The turns at the four vertices are positive for both polygons: in the order shown they are \(n(n-7),n(n+2),9(n+1),9\) for \(P\) and \(8,9n+8,n+(9n+8)(n+1),9n(n+1)+8\) for \(Q\), respectively. The origin is interior since every consecutive determinant is positive and the rays make one turn.

Put
\[
 F(a)=\sum_i d_i a_i a_{i+1},\qquad
 S(a,b)=\sum_i d_i\max(a_i b_{i+1},a_{i+1}b_i).
\]
Here \(F(a)=n^2+2n+9,\ F(b)=9n^2+18n+16,\ S(a,b)=2n^2+18n+9\).
Let \(H_i=\operatorname{conv}(C_i)\). The continuous two-triangle sum has doubled area \(d_i[a_i a_{i+1}+b_i b_{i+1}+2\max(a_i b_{i+1},a_{i+1}b_i)]\), by reading its two outer edges in slope order. Hence the total doubled local area is \(F(a)+F(b)+2S(a,b)\), and each actual \(\tau(C_i)\le 2\operatorname{area}(H_i)\) since a lattice triangle has area at least \(1/2\).

For \(ka\) with any integer \(k\ge1\), Pick's theorem gives the further upper bound
\[
 \tau(U)\le 2|U|-2
 \le k^2F(a)+F(b)+2k S(a,b)+O((k+1)n).
\]
Indeed \(U\subseteq\bigcup_i(H_i\cap\mathbb Z^2)\), and the boundary count of each \(H_i\) is \(O((k+1)n)\) with an absolute constant for these four fixed rays. Its bounded number of edges have coordinate differences of that order. The conjectured threshold for the full sum is \(k^2F(a)+F(b)+2k\sqrt{F(a)F(b)}\). Since \(\sqrt{F(a)F(b)}-S(a,b)=n^2+O(n)\), the retained sites fall short for all sufficiently large \(n\), uniformly in \(k\ge1\). Taking \(k=n+2\) makes the smaller polygon strictly interior to the larger at their common center. The calculation concerns \(\tau(U)\); summing all missing cross-sector pairs remains available in the original problem.

## Exact replay

Run from the repository root:

    python3 -B checks/planar-triangulation/matched_sector_obstruction.py

The standard-library checker enumerates the lattice sites of each input and each sector, forms literal sums, reconstructs convex hulls and counts strict interior points. It verifies nesting, the absence of parallel edges for the four-ray pairs, the individual local counts and saturation, both strict comparisons with the target, and the full-sum holes. [Checker](../../checks/planar-triangulation/matched_sector_obstruction.py)
