# Ordered minors for sparse nested polygon supports

Cole Dexter and GPT 6.2 Astra (Codex). Technical note.

For sparse nested supports, a large geometric erosion allows many possible exponents in a polynomial quotient. An ordered matching from these exponents to missing lattice sites can rule out every quotient even when the erosion is two-dimensional and arbitrarily large. This gives a sufficient condition for the planar triangulation inequality of Matolcsi and Ruzsa. The argument uses the generic two-curve interpolation theorem in the common difference lattice. For inputs with different difference groups, the earlier rigidity theorem already gives the original inequality. [Original conjecture](https://doi.org/10.1007/s00454-019-00131-9) · [Four interpolation ranks](cross-sections.md#a-test-using-all-four-ranks-when-translates-are-present) · [Difference-group rigidity](shared-difference-rigidity.md)

## Rank and the triangulation inequality

Let \(A,B\) be finite noncollinear sets generating a common planar difference lattice \(\Lambda\), translated into it. Assume a translate of \(Q=\operatorname{conv} B\) lies strictly inside \(P=\operatorname{conv} A\). Let \(U=(P\ominus Q)_\Lambda=\{s\in\Lambda:s+Q\subset P\}\). Its cardinality may be arbitrarily large. Let \(K=\mathbb C(t_b:b\in B)\), \(h=\sum_{b\in B}t_b X^b\), and let \(V_A\) be the span of the Laurent monomials with exponents in \(A\). Write \(e_A=\dim_K(V_A\cap(h))\). By Newton additivity the exponents of every Laurent quotient with product in \(V_A\) lie in \(U\). Conversely the coefficient vector of any quotient supported in \(U\) gives such a product if and only if it is in the nullspace of
\[
                    N_{z,s}=t_{z-s}\quad (z\in P_\Lambda\setminus A,\ s\in U);
\]
an absent coefficient of \(h\) is zero. Multiplication by \(h\) is injective. Thus \(e_A=|U|-\operatorname{rank} N\).

**Ordered minor.** Suppose \(s_1,\ldots,s_r\) in \(U\) and \(z_1,\ldots,z_r\) among the missing sites of \(A\) satisfy \(z_i-s_i\in B\), and one linear functional \(\nu\) puts both lists in the indicated strictly increasing order. Then \(e_A\le |U|-r\). The functional may be chosen integral by strictness. Specialize \(t_b=T^{\nu(b)^2}\). The diagonal determinant term exists, and has strictly lower total exponent than any other permutation, even if the latter is available. After expanding \(\sum_i(\nu(z_i)-\nu(s_{\pi(i)}))^2\), removing an inversion strictly decreases this unrestricted scalar cost. The sorted diagonal is available, so zeros in other permutations do not affect its uniqueness. Hence the minor is a nonzero polynomial. The same proof with missing sites of \(A^\circ\) gives a bound on its kernel \(e_I\).

**Forced doubled shifts.** For every \(d\in\Lambda\),
\[
   e_A\le\#\{s\in U:d+s\notin B\text{ or }d+2s\in A\}.
\]
Indeed \(s\mapsto d+2s\) on the complementary set is an ordered matching for a generic linear functional. In particular \(d+U\subset B\) implies \(|A\cap(d+2\cdot U)|\ge e_A\), where \(2\cdot U=\{2s:s\in U\}\). If the displayed exception count is at most one, or any ordered minor matches all but at most one shift, the full triangulation inequality follows regardless of other omissions. Here we apply the archived common-lattice, strict-containment two-code theorem. The reverse kernels vanish, and \(e_I\le e_A\le1\). With \(T=\tau(A),\,t=\tau(B)\), write \(n,m\) for the input sizes and \(i,j\) for their strict interior counts. The full uncapped gain \(n+m-3-e_A\) is at least \((T+t)/2\); the interior uncapped gain \(\max(i+m-2-e_I,n+j-2-e_A)\) is at least \((T+t)/2-1\). Both gains cap at normalized mixed area \(M\ge\sqrt{Tt}\), and the extra one in the joined estimate proves the sign. In particular a counterexample would require at least two exceptions in the displayed count for **every** \(d\). If either occupied interior is empty, use the known boundary-summand theorem. When \(e_A=0\) the joint estimate gives one full unit of surplus for positive interior counts.

## A two-dimensional family

Work in \(\Lambda=\mathbb Z^2\). Let \(R=[0,K]^2,\ K\ge2\), and take a lattice polygon \(Q\) whose interior contains a lattice translate \(d+2R\). Take \(P=Q+R\), so the real erosion is exactly \(R\) by support functions. Set \(U=R_\Lambda\). In \(B\) retain the vertices and \(d+U\), with any further sites of \(Q\); in \(A\) retain its vertices and omit \(d+2\cdot U\), with any other omissions allowed. The hulls can be chosen with different numbers of edges (a triangle and its sum with the square) and with arbitrary sparse interiors and boundaries. The ordered minor has rank \((K+1)^2\), so the full restriction kernel vanishes. In the case where the displayed holes are the only ones in \(A\), a specialization retaining just one nonzero coefficient \(t_b\) has rank at most \((\lfloor K/2\rfloor+1)^2\): all its nonzero rows come from sites of \(b+U\) in one parity class. Since \(B-B\) includes \(2(1,0),2(0,1)\), the holes form one connected component in the older anchor condition, but their coordinate extent \(2K\) prevents their inclusion in any translate of \(R=P\ominus Q\). [Interior-hole anchors](filling-holes.md)

## Exclusive interior sums need not raise the joint evaluation rank

For any integer \(K\ge2\), let \(Q=\operatorname{conv}\{(0,0),(-4K,4),(4K,4)\}\) and take \(B=Q_\Lambda\setminus\{(0,3)\}\) in \(\mathbb Z^2\). Set \(P=[-10K,10K]\times[0,10]\) and \(A=P_\Lambda\setminus\{(r,1):1\le r\le K\}\). A translate of the triangular hull fits strictly inside the rectangular hull, and both sets omit interior sites.

For every \(1\le r\le K\), the output \(z_r=(r,1)\) belongs to \(A+B^\circ\) through at least \(2K-1\) pairs \((r-s,0)+(s,1)\) with \(|s|<K\). It is absent from \(A^\circ+B\): the only possible second summand at height zero is the origin, and the required first summand was deleted. Thus these are \(K\) distinct strict interior sums exclusive to the second product orientation.

Nevertheless adjoining all \(K\) monomials to the first orientation increases its evaluation rank by zero, even on the entire generic curve \(h=0\). The relation \(x^r y h=0\) expresses \(x^r y\) in the span of the remaining terms since the constant coefficient of \(h\) is nonzero. Every other exponent belongs to \(A^\circ+B\): it already lies in a fully occupied interior row of \(A\) of height two through five and may use \(0\in B\). Thus neither the number of these exclusive sums nor their individual representation multiplicities guarantees an additional rank payment. The ordered-minor theorem uses a different test, on the actual missing-site coefficients.

From the repository root run the standard-library script with

    python3 -I checks/planar-triangulation/ordered_restriction_minors.py

The replay verifies representative finite-field specializations and actual supports of the exclusive sums. The rearrangement proof and the two unbounded families are mathematical arguments. The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Exact replay](../../checks/planar-triangulation/ordered_restriction_minors.py)
