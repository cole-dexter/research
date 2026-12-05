# A triangle-count criterion beyond twice the filled hull

**Cole Dexter and GPT 6.2 Astra. Technical note.**

Let \(A\) consist of all lattice sites of a two-dimensional convex lattice polygon, and suppose the convex hull of a finite planar set \(B\) is a translate of \(\lambda\operatorname{conv}(A)\) for \(\lambda>2\). Write \(r=1/\lambda\). Then
\[
       \tau(B)\le\frac{\tau(A)}{(1-r)^2}
       \quad\Longrightarrow\quad
       \tau(A+B)\ge (\sqrt{\tau(A)}+\sqrt{\tau(B)})^2 .
\]
The larger input can omit arbitrary sites. In particular its triangulation count can exceed that of the filled smaller input. Earlier work already handles a containing hull whose triangle count exceeds the smaller count by at most two, and establishes the sign at every \(0<\lambda\le2\) for a filled summand. The new ingredient is an estimate on how much a missing part of the larger input can grow under addition. [Nested-hull count comparison](sparse-restriction.md) · [Scale range through two](homothetic-scale-band.md) · [Original conjecture](https://arxiv.org/abs/1812.04117)

## A weighted estimate for missing sites

As in the scale-range theorem, different difference groups give the weak inequality directly. In the remaining case write the hulls as \(kP,lP\) in their common lattice, after translation, where \(r=k/l\) and \(l>2k\). Write \(V\) for twice the area of \(P\) in units of a lattice cell. With weight one for a boundary omission and two for an interior omission, set \(D_B=l^2V-\tau(B)\) and \(D_{A+B}=(k+l)^2V-\tau(A+B)\). We claim
\[
                          D_{A+B}\le C D_B,\qquad C=1+2r(1-r).       \tag{1}
\]
Both the weighted omissions and the requisite upper bounds on them add across triangles in a triangulation of \(P\) using its hull vertices. A missing seam site has weight one in each adjacent triangle. Additional sums across tiles only reduce the global deficit. [Lattice and seam reductions](coarse-triangle-samples.md)

In a triangle, use the rank-count notation of the preceding scale-range proof. A residue is the fractional part of the three homogeneous barycentric coordinates. Let \(\beta=N'/N\) be the upper-to-lower rank-size ratio in the three-coordinate box truncated at \(l-1\), with lower bounds adjusted when counting strictly interior sites. A missing upper site forces the omission of every coordinatewise smaller admissible lower site. Normalized matching for products of chains bounds the number of upper omissions by \(\beta\) times the number of lower omissions. Its proof and the five elementary formulas for \(N,N'\) apply for all \(1\le k<l\): the later signs of the polynomial slacks were where the earlier proof used \(l<2k\). [Box counts and normalized matchings](homothetic-scale-band.md) · [Hsieh and Kleitman](https://doi.org/10.1002/sapm1973523285)

For a matched pair of positive degree-one and degree-two residues, denote the lower rank sizes by \(N_R,N_B\), their upper sizes by primes, and the respective lower missing fractions by \(x_R,x_B\). Both are interior classes with weight two. The carry-free matching bounds their upper missing counts by \(N'_R x_R\) and \(N'_B\min(x_R,x_B)\). The same bound at \(k=1\) uses the identity coupling between equal ranks. Substitution in the rank formulas gives
\[
  N_R+N_B=l^2,\quad (N'_R+N'_B)/(N_R+N_B)=C,\quad
  \beta_R-C=\frac{2k(k-2l)}{l^2(l+1)}<0.
\]
Taking the common fraction \(\min(x_R,x_B)\) first and then the excess in \(x_R\), if present, gives (1) for the pair. [Residue matching](coarse-triangle-samples.md#matching-the-fractional-barycentric-coordinates)

For a degree-one residue with one zero coordinate the whole-site factor is \(\beta_R\). Write \(\beta_E\) for its strictly interior factor, and \(\delta=2k-l\). The table gives
\[
  \beta_R+\beta_E-2C=-\frac{2k(\delta+l^2-2l)}{l^2(l^2-1)}\le0.
\]
Indeed \(l\ge3\) and \(\delta+l^2-2l=l(l-3)+2k>0\). If the lower missing whole and interior counts are \(h,i\), respectively, \(h\ge i\) and their sum is the weighted deficit. Apply \(\beta_R\le C\) to \(h-i\) and the displayed pair bound to \(i\).

For the zero residue the whole and strict-interior factors are \(\beta_0,\beta_I\). Here
\[
 \begin{aligned}
 \beta_0-C&=\frac{2k[(3l-4)k-6l^2+4l]}{l^2(l-1)(l+4)}<0,\\
 \beta_0+\beta_I-2C
  &=-\frac{2k\{k(20l-16)+l(3l-2)(l-8)\}}{l^2(l-2)(l-1)(l+4)} .
 \end{aligned}
\]
For \(l\ge8\) the second line is nonpositive. The same \(h-i,i\) argument proves the claim.

For the nine smaller pairs \(3\le l\le7,\ 1\le k<l/2\), we verify the zero-class weighted shadow directly. For every integer upper triple \(u\) of degree \(l+k\) with coordinates between \(0\) and \(l-1\), send \(l^2w(u)\) units to lower triples \(v\le u\) of degree \(l\) in the same box. Here \(w=1+\mathbf1_{\min v_i>0}\) on a lower triple, with the same convention at the upper rank. The allowed receipt is \((l^2+2k(l-k))w(v)\) per lower triple. An integral flow meeting every upper demand exists in all nine cases. The companion program constructs the flow and independently verifies its arcs and both endpoint totals with integer arithmetic. In order of increasing \(l\), then \(k\), the delivered totals are \(81,288,725,750,1512,1620,2793,3038,3087\). Restrict the flow to the missing upper triples. Every one of its lower recipients must be missing, proving the zero-class contribution to (1). This completes all residue classes.

## Converting the estimate into the triangulation inequality

Put \(u=\sqrt{\tau(B)/(l^2V)}\in(0,1]\). Subtract the desired square from the lower bound on \(\tau(A+B)\) supplied by (1), and divide by \(l^2V\). The resulting expression factors as
\[
                       2r(1-u)\,[r-(1-r)u].
\]
It is nonnegative when \(u\le r/(1-r)\), precisely the density condition stated above. The completely filled case \(u=1\) also attains the original inequality with equality. The estimate by itself does not settle the range \(r/(1-r)<u<1\).

For a concrete common-lattice example, take \(P\) with vertices \((0,0),(1,0),(4,13)\), \(k=2\), \(l=7\). In the larger triangle include the vertices and the sites whose homogeneous coordinates \(z_i\) satisfy \(13(z_0+3z_1+11z_2)\equiv0\pmod7\). The three triangle counts are \(52,91,969\), and the sumset misses 48 sites. The verifier also reproduces examples at ratios \(11/4\) and \(13/2\). [Weighted zero-class certificate and physical examples](../../checks/planar-triangulation/homothetic_density.py)
