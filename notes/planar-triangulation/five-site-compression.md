# Fiber compression for a five-point triangular summand

Cole Dexter and GPT 6.2 Astra

Let \(B\subset\mathbb R^2\) consist of a triangle's three vertices and two distinct points strictly inside it. For every finite nonempty \(X\subset\mathbb R^2\), put \(g=|X+B|-|X|\). Then
\[
                 |X|\le H(g):=\left\lfloor\frac{g^2-5g+14}{10}\right\rfloor.
\]
All inequalities below concern cardinalities. The argument does not assume that any sites lie in a common lattice.

## Choosing a direction and the one-dimensional estimate

Use the [projection lemma](five-site-real-heights.md) to choose a pair of sites of \(B\) whose direction gives four distinct perpendicular heights \(T\), not contained in any arithmetic progression of five real terms. The real formulation follows from its same barycentric proof. If the heights \(\{0,r_i,s_i,1\}\) along a hull edge lie in five equally spaced terms and are distinct, then \(0\) and \(1\) are separated by three or four steps. Both interior barycentric coordinates belong to the resulting third- or quarter-grid. The finite list and exceptional configuration are then precisely those of the projection lemma. When \(r_i=s_i\), that hull edge contributes only three distinct heights; the lemma uses a different pair. In the exceptional configuration the nonedge direction gives heights \(\{-8,-3,0,4\}\), which have integer difference gcd one and diameter twelve, hence fit no real five-term progression. One of the four heights, denoted \(t_0\), is occupied twice. It may be an interior height of \(T\).

For every finite nonempty \(U\subset\mathbb R\) and such a \(T\),
\[
 |U+T|-|U|\ \ge\ k(|U|),\qquad
 k(1)=3,\quad k(2)=4,\quad k(x)=5\ (x\ge3).
\]
The [one-dimensional proof](five-site-real-heights.md) uses only the order and addition of real numbers, with one small change to its equal-gap case. For a common gap \(d>0\), the four sites of \(T\) form two maximal step-\(d\) chains. In different cosets of \(d\mathbb Z\), the two chains each gain two distinct sites upon addition of \(\{0,d,2d\}\). In the same coset, translate and divide by \(d\). The union of the two resulting integer intervals has diameter at least five, because otherwise \(T\) lies in a real progression of five terms. The intervals are separated by at least two missing integers, so their two rightward extensions by two remain disjoint. In the unequal-gap case all classifications by repeated positive differences, and their exclusion by containment in a five-term progression, hold over the reals verbatim. In particular, a four-term progression is already excluded in the two-point estimate.

## Compress each real fiber

Choose invertible real linear coordinates \((u,t)\) in which the selected pair has the same second coordinate. For a finite set \(Y\), let \(Y(t)=\{u:(u,t)\in Y\}\). Replace every nonempty \(Y(t)\) by the integer interval \([0,|Y(t)|-1]\cap\mathbb Z\), without moving its real height \(t\). Call the resulting set \(Y^*\).

For occupied heights \(a,b\) of \(X,B\), respectively, the original output at \(a+b\) contains \(X(a)+B(b)\), of size at least \(|X(a)|+|B(b)|-1\). Indeed, start at the sum of the two minima, first increase one coordinate through its entire fiber and then increase the other. The compressed output at that height is a union of initial integer intervals. Its size is exactly the maximum of these lower bounds over all \(a+b\) equal to that height. Summing over output heights proves
\[
 |X^*+B^*|\le|X+B|,\qquad |X^*|=|X|.
\]
We have \(B^*=(\{0\}\mathbin{\times}T)\cup\{(1,t_0)\}\).

For each integer \(j\ge0\) let \(U_j=\{t:(j,t)\in X^*\}\), \(V_j=\{t:(j,t)\in X^*+B^*\}\); take \(U_{-1}=\varnothing\). These are sets of **real heights**. Their exact description is
\[
 V_j=(U_j+T)\cup(U_{j-1}+t_0).
\]
Write \(u_j=|U_j|\), \(d_j=|V_j|-u_j\). Each \(d_j\ge0\), with \(d_j\ge k(u_j)\) when \(u_j>0\). Also \(d_{j+1}\ge u_j-u_{j+1}\). Thus
\[
          \sum_{\ell>j}d_\ell\ge u_j
          \quad\text{and}\quad
          \sum_{j\ge0}d_j=\widetilde g=|X^*+B^*|-|X|.
\]
The first sum includes the last nonempty output layer after the last nonempty input layer. This term is necessary even for a singleton input. The nonempty input layers form a contiguous initial segment, since the fibers are initial intervals. Apply the scalar lemma below to this list, reserving all remaining growth as a tail budget. This yields \(|X|\le H(\widetilde g)\). A nonempty profile costs at least four by its first-layer and tail requirements. Since \(H\) is nondecreasing on integers at least four and \(\widetilde g\le g\), this proves the claim.

## The sharp abstract layer budget

Consider any finite sequence of positive integer sizes \(u_j\), nonnegative charges \(d_j\ge k(u_j)\) and a nonnegative terminal reserve. Require that the reserve plus *all later charges* is at least \(u_j\) for every \(j\). Denote the whole budget by \(G\), including the reserve. Then \(\sum_j u_j\le H(G)\).

For a proof including sharpness, let \(E(G)\) be the maximum total size achievable with budget at most \(G\). The empty profile is always available. Dropping the first layer and removing any excess charge gives the following recurrence, omitting terms whose condition fails:
\[
 \max\{E(G-1),\ 1+E(G-3)\ (G\ge4), 2+E(G-4)\ (G\ge6),\ G-5+E(G-5)\ (G\ge8)\}.
\]
Here \(E(0)=0\). The large-layer term is sharp because an initial size \(G-5\) may be placed before an optimal profile padded to the full tail budget \(G-5\). Padding through added terminal reserve preserves all existing constraints. Thus \(E(0),\ldots,E(8)=(0,0,0,0,1,1,2,2,3)\). These values agree with \(H(G)\) for \(2\le G\le8\) and are smaller than \(H\) for \(G=0,1\). For the underlying unfloored polynomial \(P(G)=(G^2-5G+14)/10\),
\[
 P(G)-P(G-3)=3(G-4)/5,\quad
 P(G)-P(G-4)=(4G-18)/5,\quad
 P(G)-P(G-5)=G-5.
\]
For \(G\ge9\), the first two differences exceed one and two respectively, and \(P(G)\ge P(G-1)\). The last identity yields equality with the large-layer term after taking floors. Induction gives \(E(G)=H(G)\) at every \(G\ge2\). This sharpness is for the abstract budget. The geometric example \(B=\{(0,0),(1,0),(2,5),(1,1),(1,2)\}\) also attains the bound at arbitrarily large budgets: for the lattice points of \(k\operatorname{conv} B\) one has \(g=5k+4\) and \(|X|=(5k^2+3k+2)/2=H(g)\). See the [Ehrhart calculation](ehrhart-correction.md).

## Independent lattice transfer

If \(B\) is originally contained in a translate of its rank-two difference lattice \(L\), first translate it into \(L\). Split \(X\) by cosets of \(L\). Their sumsets with \(B\) stay in those distinct cosets. In each occupied coset, choose an integer lattice basis with its first vector primitive in the direction of the selected site pair and apply the same compression in those coordinates. For nonempty cosets each growth \(g_i\) is at least four. On such growths, \(P(a+b)-P(a)-P(b)=(2ab-14)/10\ge1\), hence \(H(a+b)\ge H(a)+H(b)+1\). Summing therefore preserves the bound.

For a second reduction when \(X,B\) have coordinates of arbitrary rational rank, translate origins and let \(\Gamma\) be the subgroup of \(\mathbb R^2\) generated by their finitely many point vectors as planar vectors. It has a finite integral basis since it is finitely generated and torsion-free. Approximate the two real coordinates of each basis vector by rationals and extend additively. Every distinct pair of the finitely many sites in \(X,B,X+B\) remains distinct for a sufficiently small perturbation; exact coincidences of sums persist by additivity. The three vertices of \(B\) remain noncollinear and its two specified strictly interior points remain strictly inside by continuity of barycentric determinants. This transfers the *cardinality* theorem through a rational model and clearing denominators. Any subsequent interior-point memberships in other sets must be computed in the original configuration. The direct real proof above requires no perturbation.

## Replay and verification scope

The Lean file proves the abstract upper bound for every list of integer sizes, actual charges and terminal reserve satisfying the written hypotheses. The projection, compression and exact sharpness argument are the mathematical proofs above. The Python checker tests the recurrence, geometric layer identities and a family of equality examples using integer arithmetic.

```sh
lean -DwarningAsError=true proofs/planar-triangulation/LayerBudget.lean
python3 -B checks/planar-triangulation/five_site_layers.py
```

The Lean replay uses Lean 4.33.1 and Std. Both audited theorems use only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](../../proofs/planar-triangulation/LayerBudget.lean) · [Exact finite checks](../../checks/planar-triangulation/five_site_layers.py)
