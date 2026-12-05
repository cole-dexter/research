# Arbitrary smaller supports and a larger polygon with every interior site occupied

Cole Dexter and GPT 6.2 Astra. Technical note.

Let \(P\) be a two-dimensional polygon in a planar lattice \(\Lambda\), and let \(1\le k<l\) be integers. Let \(A\subseteq kP\cap\Lambda\) and \(B\subseteq lP\cap\Lambda\) contain the vertices of their respective hulls. Assume only that every lattice point in the strict interior of \(lP\) belongs to \(B\). Both inputs can omit boundary sites, and the smaller input can omit any of its other sites. Then
\[
                    \sqrt{\tau(A+B)}\ \ge\ \sqrt{\tau(A)}+\sqrt{\tau(B)} .
\]
Equality holds precisely when both inputs are filled in the stated lattice. Translations of the inputs and simultaneous invertible affine changes of lattice coordinates preserve the conclusion. At equal scale the published equal-hull theorem supplies the inequality and allows both inputs to omit interior points. Its equality condition is separate.

Böröczky and Hoffman record the filled homothetic equality case. The original five-author paper proves the equal-hull and three-point theorems. Our earlier proof for a completely filled larger polygon uses a cyclic assignment in triangle coordinates. To allow missing sites on the larger boundary we ensure that the assigned larger summand lies strictly inside its triangle, and use a second missing site when an assignment lands on the smaller boundary. [Böröczky–Hoffman, p. 76](https://msp.org/involve/2015/8-1/involve-v8-n1-p07-s.pdf) · [Böröczky et al., Theorems 2 and 7](https://arxiv.org/abs/1812.04117) · [Earlier cyclic assignment](filled-homothetic-hulls.md)

## Counting the missing output sites

Use lattice area and set \(V=2\operatorname{area}(P)\), \(x=l/k>1\). Write \(I_A,E_A,E_B\) for the numbers of omitted strict interior or boundary sites indicated by the subscripts. By Pick's theorem and the planar triangulation formula, the deficits in triangle count from the filled hulls are \(D_A=2I_A+E_A\) and \(D_B=E_B\). The output has deficit \(2H+E_C\), where \(H\) counts missing strict interior sites. On each edge the sum of two nonempty finite subsets of the line has cardinality at least the sum of their cardinalities minus one. The occupied vertices give
\[
              E_C\le E_A+E_B .
\]
Weighted arithmetic–geometric mean gives
\[
 \bigl(\sqrt{k^2V-D_A}+\sqrt{l^2V-D_B}\bigr)^2
 \le (k+l)^2V-(1+x)D_A-(1+1/x)D_B .
\]
Hence it suffices to prove
\[
                  2H\le 2(1+x)I_A+xE_A+x^{-1}E_B. \tag{1}
\]

Triangulate \(P\) using only its hull vertices. For one triangle \(T=\operatorname{conv}(v_0,v_1,v_2)\) write a point in \(mT\) in homogeneous barycentric coordinates \(z_i\ge0\) of sum \(m\), so the point equals \(\sum_i z_i v_i\). If \(z/(k+l)\) is on an open interior seam, one of its two nonzero coordinates at degree \(k+l\) exceeds \(k\). Subtracting the corresponding occupied vertex \(kv_i\) gives a lattice point in the open seam of \(lP\), hence a member of \(B\). The same argument represents every point in a triangle interior having any \(z_i>k\). Thus every interior hole lies strictly inside a unique triangle, with
\[
                g=l-k\le z_i\le k \qquad (i=0,1,2).
\]
The lower bounds follow from the sum and the two other upper bounds. In particular there are no such candidates when \(l>2k\).

## Fractional triangle coordinates

First suppose that the three coordinates of a hole are not all integers. Use indices modulo three and put
\[
 \alpha_i=\{z_i\},\quad h_i=\mathbf1_{\alpha_i>0},\quad
 p_i=\lfloor k-z_i\rfloor,\quad d=\sum_i\alpha_i,\quad e=\sum_i(h_i-\alpha_i).
\]
Both \(d,e\) are positive integers, and \(\sum p_i=k-g-e\). Choose three integers \(s_i\in[0,g+e-2]\) with sum \(g+2e-3\), depending only on the fraction vector and \(g\). For instance, fill the three slots greedily in index order. This is possible because the requested sum is nonnegative and the total capacity exceeds it by \(2g+e-3\ge0\). Set
\[
 a_i=\alpha_i+p_{i+1}+1-h_i+s_i,
 \qquad b_i=z_i-a_i=g+e-1+p_{i+2}-s_i.
\]
All \(a_i\) are positive, the \(b_i\) are positive integers, and \(\sum a_i=k\), \(\sum b_i=l\). Thus \(b=\sum_i b_i v_i\) is an occupied lattice site in the interior of \(lT\), and \(a=z-b\) is a lattice site in the interior of \(kT\). A hole forces \(a\notin A\). From \(a_i\) one recovers \(\alpha_i\), then \(h_i,s_i,p_i\), then \(z_i\). This assignment is injective within each triangle. The image has fractional barycentric coordinates.

## Integral triangle coordinates

Now suppose the \(z_i\) are integers. Set \(p_i=k-z_i\), \(q_i=p_{i+1}\). These are nonnegative and \(\sum q_i=k-g\). First take \(k>g\). When all \(q_i>0\) choose \(i=0\). Otherwise choose the unique \(j\) with \(q_j=0\) and \(q_{j+2}>0\), and take \(i=j+1\). Such a \(j\) exists and is unique on a three-cycle with one or two zero entries. Define
\[
  a_r=q_r+g\mathbf1_{r=i},\qquad
  b_r=z_r-a_r=g+q_{r+1}-g\mathbf1_{r=i}.
\]
Here \(\sum a_r=k\); the choice makes every \(b_r\) a positive integer. Thus \(b\in B\) and \(a\notin A\). If all \(q_r\) were positive, the image \(a\) is positive and the fixed index recovers \(q\). Otherwise \(a_j=0\) is its sole zero, which recovers \(i\), then \(q\). This gives an injection to missing sites within the triangle. Its images have integral coordinates, disjoint from those in the preceding construction.

An image in a triangle interior has at most one preimage. An image on a seam has at most two because only two triangles meet there, so a missing interior lattice site of \(A\) can pay for at most four units in \(2H\). Its allowance in (1) is \(2(1+x)>4\). If \(a\) instead lies on the boundary of \(kP\), it is in the open edge opposite \(j\). Only one triangle can charge it. There is a second missing site
\[
                         b^*=z-kv_{j+1}.
\]
Indeed \(q_j=p_{j+1}=0\) means \(z_{j+1}=k\). The other two coordinates of \(b^*\) are positive, so it lies on the open edge of \(lT\) opposite \(j+1\). It is absent from \(B\), since \(kv_{j+1}\) is occupied. This edge must be a hull edge. Each such \(b^*\) identifies the unique incident triangle, then the opposite vertex and the original \(z\). Thus the boundary charges use disjoint pairs of missing sites, one from each input. Their allowance \(x+1/x>2\) pays for the two units contributed by their hole.

## The exceptional center

If \(g=k\), then \(l=2k\). The only candidate in a triangle is \(z=(k,k,k)\). Subtracting each occupied vertex gives a point in the open opposite edge of \(lT\). Thus a hole would require all three edges to be exterior and all three of those sites to be absent from \(B\). A triangle in this triangulation with three exterior edges is all of \(P\). Each nonvertex \(a\in A\) would have all three coordinates strictly less than \(k\), giving a strictly interior representation \(z-a\in B\). Hence a missing center also forces \(A\) to consist of the three vertices. If \(kP\) has any other lattice site, (1) gives at least \(2+3/2>2\) units for this one hole. Otherwise \(k=1\) and \(P\) is a unimodular triangle by Pick. Its double has only the three vertices and three edge midpoints. A hole forces both inputs to consist of their three vertices, and their sum has nine occupied boundary sites, giving \(\tau(A+B)=7>(\sqrt1+\sqrt1)^2\).

Away from the exceptional center the proof gives a count before applying the numerical allowance. If \(I_0\) is the number of missing smaller sites in the open triangles and \(I_1\) the number on the internal seams, then
\[
               H\le I_0+\min\{2I_1+E_A,E_B\}.
\]
Indeed every assignment to an open tile edge, including an internal seam of the smaller input, also identifies the distinct omitted larger boundary site \(b^*\) by the same argument.

This establishes the sign in every case. In (1) every assigned hole uses strictly less than the allowance for its missing inputs. When there are no interior holes, any input omission still gives strict slack there. With both inputs filled the boundary estimate and the assignments give a filled output, which attains equality. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands.

The geometry, fractional assignment and global count are written proofs. The standalone Lean file proves recovery and injectivity of the integral assignment, positivity of its larger part, and conservation of coordinates and degrees. It also proves that the nonintegral correction slots have sufficient capacity. The Python replay enumerates actual sumsets and independently checks the assignments, including a quadrilateral where two distinct output holes charge the same missing point on an internal seam. When both interiors are occupied there is a sharper classification of the possible holes. [Lean certificate](../../proofs/planar-triangulation/HomotheticHoleCharge.lean) · [Exact sumset and assignment replay](../../checks/planar-triangulation/larger_interior_smaller_arbitrary.py) · [Interior hole classification](homothetic-filled-interiors.md)
