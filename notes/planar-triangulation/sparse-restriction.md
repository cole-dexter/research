# Multiples of a generic polynomial supported on a sparse nested set

Cole Dexter and GPT 6.2 Astra · research note · December 2, 2026.

The larger set can omit lattice sites even far from its boundary. The following calculation controls the dimension of its multiples of a generic polynomial on the smaller set. The geometric estimates come from the [curve-product and count proof](exceptional-triangle-counts.md) and [the two-curve interpolation argument](cross-sections.md).

## Differentiating the generic polynomial


Let B be a saturated polygon support with at least two interior sites, t=τ(B), j=I(B), b=|B|−j, and A any fixed lattice support. Let h=Σ t_z x^z with independent generic coefficients, over K=ℂ(t_z:z∈B). In the Laurent ring over K, define E_l to be the residue of h^(−l)(W_A∩h^lR) modulo h. Its dimension n_l is the dimension of the l-th successive quotient; n_0=u=dim(W_A|_{h=0}) and Σn_l=n. The filtration is finite by Newton width. For l≥1, if f=h^l v has support in A, differentiating its coefficients in t_z gives another element of W_A, congruent to l h^(l−1)x^z v modulo h^l. Characteristic zero therefore gives V_B E_l⊂E_{l−1} in the function field of the curve. This proof works despite cancellations among Laurent multiples, and does not assume that an erosion-support sum lies in A.

Consequently c_l=n_{l−1}−n_l is at least the known curve multiplication gain at positive mass n_l. The budget after index l telescopes to n_l (include the terminal output-only charge). The history beginning at l=1 has budget u and mass e=n−u. The established profile theorem for all admissible histories gives
```
n−u ≤ F_t(u)+(j−1)/2,   F_t(x)=1+x(x−t)/(2t).
```
One can extend constants to an algebraic closure before using the geometric estimates. The generic h defines a smooth geometrically integral curve on its toric compactification, and vector-space dimensions and the regular multiplication relations above are preserved by extension. This derivative observation gives the sparse analogue of the ordinary saturate-and-erode estimate. It also applies to the actual interior support A°. If u is large, the one-curve calculation gives |A+B|≥n+u+t. When A has the larger noncontained hull and B is full, e_B=e_J=0, the interior evaluation calculation supplies I(A+B)≥i+j+min(M,u+j−2). Therefore u+j−1≥√(Tt) suffices. The differential estimate alone does not imply this condition in every sparse nested configuration.


## An incidence bound and two consequences for arbitrary real inputs

The derivative inclusion itself holds for every full-dimensional support $B$ generating the difference lattice; it does not require saturation. Its monomials restrict on the generic curve to a linear system of dimension $m-1$ and degree $D_Q=2\operatorname{area}(Q)$. Here areas are normalized by a lattice cell. The common difference lattice embeds the dense torus, and the general intersection of two curves with this same Newton polygon has $D_Q$ torus points. The general-curve product estimate thus gives, whenever $n_1>0$,
$$
n_0\ge n_1+\min\{D_Q,\ m-3+\min(n_1,m-2)\}.
$$
[Curve product estimate](two-interior-summand.md#a-curve-product-estimate)

Suppose the larger hull $P$ properly contains a translate of $Q$. For any support $S$ in $P$ with $N$ sites, let $e_S$ be the dimension of its multiples of the generic $h$ with support $B$. If $e_S>0$, projectivize the incidence of pairs $(h,f)$ where $f\in V_S$ is a nonzero multiple of $h$. Over a dense open set of $h$ it has dimension $m-1+e_S-1$. For a fixed $f$ there are only finitely many possibilities for $h$ up to scale. Indeed a generic $h$ is irreducible, the Laurent polynomial ring is factorial, and the prescribed Newton polygon fixes any possible monomial factor among associates. Projection to the projectivized $f$-space therefore gives $e_S\le N-m+1$. If $S=A$, the image misses the dense open set of irreducible polynomials with full polygon $P$: the only irreducible multiples of $h$ have polygon a translate of $Q$. This gives the sharper $e_A\le n-m$ when $e_A>0$. All generic dimensions can be taken on rank-constant coefficient loci: Newton containment bounds quotient exponents in a finite set, and divisibility there is a linear incidence for fixed $h$.

Write $e=e_A$, $e_I=e_{A^\circ}$, $T=\tau(A)$, $t=\tau(B)$, $s=\sqrt{Tt}$, $\alpha=(T+t)/2$. Both reverse kernels vanish. With positive interior counts the [interpolation result](cross-sections.md) gives
$$
\tau(A+B)\ge T+t+1+\min(M,F_0)+\min(M,J_0),\qquad M\ge s,
$$
where $F_0=n+m-3-e$ and $J_0=\max(i-e_I+m-2,n-e+j-2)$. Here $M$ is an integer by the mixed-area formula or the reduced torus intersection.

**The triangulation inequality holds when the input cardinalities differ by at most five**, allowing arbitrary sparse supports and arbitrary real coordinates. Use [rigidity](shared-difference-rigidity.md) to rule out a counterexample in the common difference lattice. Incomparable hulls and translated equal hulls are already covered. Orient $P$ as the properly containing hull. A zero $e$ gives the result directly by full and interior interpolation. Otherwise $0<n-m\le5$. The earlier [small-interior theorems](three-interior-summand.md) allow us to take $i,j\ge4$, whence $m\ge7$. The incidence bounds give $e\le5$ and $e_I\le\max(0,i-m+1)\le3$ since $i\le n-3$. For either support $S=A,A^\circ$, if a layer at level two or higher occurs, the derivative inclusions imply $E_2\ne0$. Multiplication of a nonzero member of $E_2$ by the $m-1$ dimensional curve system injects that system into $E_1$. Thus $\dim E_1\ge m-1\ge6$, impossible since $e_S\le5$. Consequently $\dim E_1=e_S$. For $e\ge3$ the curve estimate with $D_Q\ge t=m+j-2\ge m+2$ gives $n\ge2e+m\ge m+6$. For $e_I\ge2$ it gives $i\ge2e_I+m-1\ge m+3$, whereas $i\le n-3\le m+2$. Thus $e\le2$ and $e_I\le1$.

Now $F_0\ge n+m-5\ge\alpha$ and $J_0\ge\alpha-(e+e_I)/2\ge\alpha-3/2$. Since $J_0$ is integral and $2\alpha$ is integral, $J_0\ge\lfloor\alpha\rfloor-1$. When $M\ge\lceil\alpha\rceil$, adding the two capped terms and one gives at least $\lceil\alpha\rceil+\lfloor\alpha\rfloor=2\alpha$. When $M<\lceil\alpha\rceil$, the same sum is at least $2M$ because $M\le\lfloor\alpha\rfloor$. Either lower bound is at least $2s$.

**A second restriction uses triangle counts without a cardinality-gap assumption.** In the same proper containment orientation, $T\le t+2$ suffices. When $e>0$, the incidence bound gives $F_0\ge2m-3=t+b-1$ and $J_0\ge m+j-2=t$, where $b=m-j\ge3$. Since $\sqrt{Tt}<t+1$, the two capped terms are at least $s$ and $s-1$. The case $e=0$ follows as before. Neither restriction assumes the two sets are filled lattice polygons.

The [Schur-product rank theorem](schur-product-rank.md) gives a further bound under its stated codimension hypotheses.
