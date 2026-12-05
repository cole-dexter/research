# Parallel bases and synchronized trapezoid slices

Cole Dexter and GPT 6.2 Astra. Technical note.

Let \(P,Q\) be full-dimensional lattice trapezoids with a common base direction. In lattice coordinates take those bases horizontal and let the lattice heights be \(r,s\). Triangles are allowed if every intermediate integer row is occupied. For trapezoids with two nontrivial bases this is automatic, since the section width interpolates between two positive integers. For their filled lattice sets \(A,B\),
\[
 \tau(A+B)\ge (1+s/r)\tau(A)+(1+r/s)\tau(B).
\]
The square-root triangulation conjecture follows, with equality precisely for positively homothetic inputs. Every inclination of the nonhorizontal edges is allowed.

**Proof.** The integer bottom-to-top chords of \(P\) realize the grid of all slopes in steps of \(1/r\) between the least and greatest endpoint differences divided by \(r\). This follows by subtracting two full integer intervals. Both affine wall slopes belong to that grid. The closed unit bands \([m,m+1]\) meeting the grid have consecutive integer indices, as the mesh is at most one. The same holds for \(Q\). If the two sets of bands are disjoint, an integer strictly separates the entire slope ranges. The separated-slopes theorem supplies the asserted directional bound. Equality there would require both polygons to be rectangles after the same integral shear, which would give them a common chord slope. [Separated-slopes theorem](separated-slopes.md)

If a band meets both grids, the full lattice sum equals the lattice sites of the geometric sum by the common-chord theorem. The horizontal sections obtained by adding the input sections at the same fraction of their respective heights already have total area \((r+s)(\operatorname{area}P/r+\operatorname{area}Q/s)\). Thus Pick's theorem gives the inequality. More precisely the excess in twice the area of the sum over twice this synchronized area is
\[
 rs\big(|d^-_P-d^-_Q|+|d^+_P-d^+_Q|\big)
\]
where \(d^-,d^+\) are the left and right wall slopes. For the left boundary concatenate the two slopes in increasing order to minimize abscissa; for the right boundary concatenate them in decreasing order. Comparing each broken line with its straight chord gives the two triangle areas after doubling. Thus directional equality is equivalent to both respective wall slopes being equal. [Common-chord theorem](lattice-row-holes.md)

**Gluing.** The same directional and square-root inequalities hold for two filled lattice polygons admitting cuts at the same fractions \(0=t_0<\cdots<t_h=1\) of their heights, provided that every vertex is on a cut, every cut section has lattice endpoints on each polygon, and all their intermediate integer levels are occupied. Apply the result to pairs of corresponding slabs. The height ratio is always \(r/s\). Each local sum has a full lattice interval on each horizontal seam by addition of the two cut rows. Its triangulation therefore agrees with the neighboring one along the seam. The resulting disk lies in the full sum hull; triangulate exterior gaps and insert the remaining sum sites. The input counts add by Pick, and the output triangle count can only grow. This proves the bound.

Equality in the original square-root inequality forces directional equality in each slab and \(\tau(A)/r^2=\tau(B)/s^2\) by weighted arithmetic-geometric mean. Thus the left profiles satisfy \(L_P(rt)=(r/s)L_Q(st)+c_-\) and the right profiles the corresponding identity with \(c_+\), after normalizing the bottom heights to zero. The constants are the same across successive slabs by continuity. Integrating the widths and using the area relation yields \(c_-=c_+\), giving positive homothety. Conversely homothetic lattice polygons have exact lattice addition and attain equality. The triangle case is subject to the row hypothesis; a narrow lattice triangle can skip levels at its apex. The argument covers no unrestricted sparse-summand claim. [Equality and exact addition for compatible fans](https://arxiv.org/abs/0711.4393)

This is a written deduction from the two cited row theorems. The independent review checked the band alternative, the area surplus and the normalized-width equality condition. An exact enumeration checks the directional inequality and its equality condition on 276 pairs. [Integer replay](../../checks/planar-triangulation/mixed_lattice_holes.py)
