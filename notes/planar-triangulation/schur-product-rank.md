# Schur-product ranks on a toric complete intersection

Cole Dexter and GPT 6.2 Astra · technical note.

Let \(A,B\) be finite subsets of a common rank-two lattice, with two-dimensional hulls \(P,Q\). Assume \(B=Q\cap\Lambda\), \(Q\) has \(j\ge1\) interior lattice points, and a translate of \(Q\) is properly contained in \(P\). Write \(V_S\) for the span of the Laurent monomials indexed by \(S\). Take general \(h\in V_B\), \(g\in V_A\) over \(\mathbb C\). Their torus intersection \(Z\) consists of \(M\) distinct points. Denote the evaluation codes on \(Z\) by \(C_S\), and their coordinatewise product span by \(C_A C_B\). Let \(e_A=\dim(V_A\cap(h))\), \(r_A=\dim C_A\), and \(r=\dim C_B=|B|-1\).

**Rank bound.** Suppose \(e_A>0\). If \(r_A+r-1\le M-2\), then
\[
                         \dim(C_A C_B)\ge r_A+r.
\]
In the full-sumset interpolation bound this raises the contribution \(F_0=r_A+r-1\) by at least one under the stated conditions. There are examples of arbitrarily large genus with \(F_0=M-1\) and product rank exactly \(F_0\). The [complete planar proof](../../papers/planar-triangulation-inequality.md) treats arbitrary finite noncollinear summands. [Two-curve interpolation](cross-sections.md#two-general-curves-on-the-torus) · [Sparse restriction and its derivative filtration](sparse-restriction.md)

## The square of the smaller code

Let \(X\) be the smooth projective model of \(h=0\). Its genus is \(j\). The polygon system induces a basepoint-free line bundle \(L\) of degree \(d=2\operatorname{area}(Q)=2j+b-2\), where \(b\ge3\) counts boundary lattice sites and the lattice cell has area one. The system from \(P\) has degree \(M\) on \(X\), and a general section cuts out \(Z\), without boundary zeros in its toric trivialization. The mixed-area inequality and strict containment give \(M\ge\sqrt{2\operatorname{area}(P)d}>d\). [Khovanskii, *Newton polyhedra and the genus of complete intersections*](https://doi.org/10.1007/BF01077562) · [Intersection and restriction hypotheses](cross-sections.md#two-general-curves-on-the-torus)

Riemann–Roch gives \(h^0(L)=d-j+1=|B|-1\), since \(d\ge2j+1\). The restrictions of \(V_B\) span these sections: a multiple of \(h\) supported on \(Q\) is a scalar multiple by its Newton polygon. Evaluation on \(Z\) is injective since \(M>d\). Also \(V_B^2=V_{2Q\cap\Lambda}\) by unimodular triangulation. Its restriction kernel is \(hV_B\), again by Newton polygons. Pick's formula yields \(|2Q\cap\Lambda|-|B|=2d-j+1=h^0(2L)\), so all sections of \(2L\) occur. Here multiples of line bundles are written additively. [Riemann–Roch](https://stacks.math.columbia.edu/tag/0BS6)

In particular, if \(M=2r+a\) with \(a\ge0\), then
\[
 \dim C_B^2=2r-1+j-h^0(2L-Z)
 \ \ge\ 2r-1+\min\{j,\lceil a/2\rceil\}.
 \tag{1}
\]
Indeed \(D=2L-Z\) has degree \(2j-2-a\). A negative degree gives \(h^0(D)=0\), and a nonspecial \(D\) gives \(h^0(D)=j-1-a\). In the remaining case where both \(D\) and \(K_X-D\) have sections, Clifford's inequality gives \(h^0(D)\le1+\lfloor\deg D/2\rfloor\). One can see this directly by multiplying their sections into \(H^0(K_X)\). Bases with distinct vanishing orders at a smooth point give at least \(h^0(D)+h^0(K_X-D)-1\) distinct product orders. This dimension bound and Riemann–Roch give Clifford's inequality. At \(a=0\), equality \(\dim C_B^2=2r-1\) holds exactly when \(2L-Z\simeq K_X\), by Riemann–Roch in degree \(2j-2\).

## From the square to the mixed product

Put \(U=V_A|_X\), using the torus trivializations. If \(e_A>0\), the derivative filtration gives \(U\supseteq v(V_B|_X)\) for some nonzero rational function \(v\) on \(X\). More explicitly, a nonzero highest layer of \(h\)-multiples gives a nonzero first layer by successively differentiating with respect to generic coefficients of \(h\). Differentiating a first-layer representative with respect to each coefficient puts each \(v x^z\), \(z\in B\), in \(U\). These assertions hold at a general specialization since they concern ranks of bounded finite-dimensional systems. [Derivative inclusions](sparse-restriction.md#differentiating-the-generic-polynomial)

Thus \(\dim U\ge r\). Equality would identify the projective maps on \(X\) defined by \(V_A\) and \(V_B\) up to change of coordinates, since a common rational multiplier cancels. Their basepoint-free hyperplane systems have degrees \(M\) and \(d\), respectively, contradicting \(M>d\). Evaluation on \(Z\) kills exactly the line spanned by \(g|_X\) in \(U\): the ratio of another section vanishing on its full simple divisor to \(g|_X\) is regular on \(X\). Hence \(r_A=\dim U-1\ge r\). A general \(g\) avoids the zeros and poles of \(v\), so \(C_A C_B\) also contains an invertible coordinate scaling of \(C_B^2\). Formula (1) supplies an additional numerical lower bound directly.

Uniform position for the two hyperplane sections makes both generic evaluation codes MDS, meaning that every choice of as many columns as the code's dimension is independent. The joint-lattice argument applies even when the differences of \(A\) alone generate a proper sublattice. The filled polygon \(B\) generates the lattice by unimodular triangulation, and a general \(h\) separates the finitely many sheets of the monomial map of \(A\) on its curve. In particular the product has dimension at least \(\min(M,r_A+r-1)\). If it attained \(r_A+r-1\le M-2\), the inverse theorem of Mirandola and Zémor would make \(C_B\) a generalized Reed–Solomon code. Its square would then have dimension \(2r-1\). But \(M\ge r_A+r+1\ge2r+1\), contradicting (1). The argument also applies to \(C_{A^\circ} C_B\) when \(V_{A^\circ}\cap(h)\ne0\): the derivative inclusion gives \(\dim(V_{A^\circ}|_X)\ge r\), and the interior subseries loses no dimension on \(Z\). [Mirandola and Zémor, Theorem 4.2](https://arxiv.org/pdf/1501.06419#page=10) · [Uniform position and interior subseries](cross-sections.md)

Mirandola and Zémor state their theorem over finite fields. For fixed dimensions and length, the complex implication follows by constructibility over \(\mathbb Z\). On pairs of generator matrices, the minor conditions for MDS and for product rank are constructible. So is the conclusion: introduce distinct points of \(\mathbb P^1\), the two invertible row-basis changes and nonzero column multipliers, and project the corresponding homogeneous Veronese evaluation equations. The complement inside the hypothesis locus parametrizes failure over algebraically closed fields. A complex failure would give a constructible image in \(\operatorname{Spec}\mathbb Z\) containing its generic point, hence containing closed primes. A nonempty such fibre has a point over \(\overline{\mathbb F}_p\); its entries lie in a finite field, where Theorem 4.2 supplies the forbidden representation. [Mirandola and Zémor, *Critical pairs for the Product Singleton Bound*](https://doi.org/10.1109/TIT.2015.2450207) · [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K)

## A family attaining the codimension-one bound

For \(s\ge3\), take \(B=(s\Delta)\cap\mathbb Z^2\) for the standard simplex \(\Delta\), and \(A=B\cup\{(s+3,0)\}\). The projective curve \(X\) is a smooth plane curve of degree \(s\), with \(L=\mathcal O_X(s)\). The homogenization of \(g\) has degree \(s+3\) and restricts to a nonzero multiple of \(x^{s+3}\) at infinity. A general \(h\) avoids its sole zero there, and genericity avoids common roots on the coordinate axes. Thus \(Z\) is the reduced divisor of this section, of degree \(s(s+3)=2r\).

On \(Z\), the equation \(g=0\) expresses the extra monomial in terms of \(B\), so \(C_A=C_B\). We have \(e_A>0\) since \(h\in V_A\). Adjunction gives \(2L-Z\simeq\mathcal O_X(s-3)=K_X\). The equality case of (1) gives
\[
                     \dim(C_A C_B)=2r-1=M-1.
\]
Thus the original one-unit rank deficit at this endpoint occurs for actual nested planar sets, with genus \((s-1)(s-2)/2\).

An independent check uses the Hilbert function of the plane complete intersection of degrees \(s\) and \(s+3\). At degree \(2s\) the two defining equations give independent spaces of multiples because their first common multiple has degree \(2s+3\). The evaluation rank is therefore \(\binom{2s+2}{2}-\binom{s+2}{2}-\binom{s-1}{2}=s(s+3)-1\), the same codimension-one value.
